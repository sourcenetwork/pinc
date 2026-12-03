//! Endpoint events: which belong to the hub stream, and what the node does with each.
//!
//! The connectivity client sees every event first. Then the events of sessions that speak the hub protocol drive the
//! hub stream: a session coming up opens the write stream and tells membership (one the full session table cannot
//! record is closed instead, as a layer's is); bytes become frames; a close tells membership, backs the dial off and,
//! at a hub, may adopt the member's older live session. Every other event is the application's and passes through
//! unchanged.
//!
//! A session belongs to the hub logic, to a layer or to the application by its protocol id, and the stream, the
//! room-to-open and the datagram events of a hub or layer session reach only that owner, whether or not the node
//! recorded the session; the lifecycle events and the ones the host must answer (a key request, a path or sleep
//! change) reach the application as well.
//!
//! A hub that holds members ([`Node::hold_members`]) takes up a member's session only when the host releases it: until
//! then the session is up but not attached, membership has not heard of it and its stream events are dropped: what the
//! peer writes stays unread in the endpoint, and is read from the start once the released session's peer writes again,
//! as it does to answer the hub's first frame.
//!
//! Invariants: a hub-protocol session produces no stream, room or datagram event for the application, not even a stop
//! of its stream; a frame is parsed only from bytes of a session of its peer; a stream that breaks the framing is
//! reset and forgotten, never guessed at; no byte of a held session is read before its release.

use pinc_core::{Command, EndReason, Event, Role, SessionId};
use pinc_membership::NodeId;
use pinc_membership::session::LEAVE_CODE;
use pinc_transport::conn::CloseReason as TransportClose;
use pinc_transport::stream::StreamId;

use crate::config::{
    DENIED, HUB_URGENCY, Nanos, REDIAL_SOON, SESSION_LIVED, SURVIVOR, SURVIVOR_HAVE, Store, TABLE_MAX,
};
use crate::ep::Ep;
use crate::event::NodeEvent;
use crate::io::{Link, Sess};
use crate::node::Node;
use crate::trace::{NodeTrace, tag};

/// The close code a session ended with, 0 when it ended without one (or by our own close).
const fn close_code(r: EndReason) -> u64 {
    match r {
        EndReason::Transport(TransportClose::Peer { error } | TransportClose::Violation { error }) => error,
        _ => 0,
    }
}

/// The session of a stream, room-to-open or datagram event: the events a session's owner alone may see.
const fn data_session(ev: &Event) -> Option<SessionId> {
    match *ev {
        Event::StreamOpened { session, .. }
        | Event::StreamReadable { session, .. }
        | Event::StreamWritable { session, .. }
        | Event::StreamReset { session, .. }
        | Event::StreamStopped { session, .. }
        | Event::OpenReady { session }
        | Event::DatagramReceived { session } => Some(session),
        _ => None,
    }
}

impl<E, P, St, const R: usize, const PEERS: usize, A> Node<E, P, St, R, PEERS, A>
where
    E: Ep,
    P: pinc_crypto::Provider + Clone,
    St: Store,
    A: crate::apps::Apps<P>,
    E::Src: crate::apps::ServeSource<A::Values>,
{
    pub(crate) fn events_step(&mut self, now: Nanos) -> bool {
        let mut did = false;
        loop {
            let ev = if let Some(e) = self.conn.poll_event() {
                e
            } else if let Some(e) = self.io.next_reply() {
                e
            } else if !self.io.out.can_take() {
                break;
            } else if let Some(e) = self.io.ep.poll_event() {
                e
            } else {
                break;
            };
            did = true;
            self.on_event(now, ev);
        }
        did
    }

    fn on_event(&mut self, now: Nanos, ev: Event) {
        self.conn.observe(now, &mut self.io.ep, &ev);
        if let Event::Closed { session, .. } = ev {
            self.io.shed.remove(&session);
            self.io.held.remove(&session);
        }
        if data_session(&ev).is_some_and(|s| self.io.shed.contains(&s)) {
            return;
        }
        if data_session(&ev).is_some_and(|s| self.io.held.contains_key(&s)) {
            return;
        }
        if let Some(layer) = self.event_layer(&ev) {
            self.on_layer_event(now, layer, ev);
            return;
        }
        let alpn = self.io.alpn;
        match ev {
            Event::Connected {
                session, node, alpn: a, ..
            } if a.as_bytes() == alpn => {
                self.hub_connected(now, session, &node);
                self.io.emit(NodeEvent::Endpoint(ev));
            }
            Event::Incoming { session, node, alpn: a } if a.as_bytes() == alpn => {
                self.hub_incoming(now, session, &node);
                self.io.emit(NodeEvent::Endpoint(ev));
            }
            Event::ConnectFailed {
                node, alpn: a, reason, ..
            } if a.as_bytes() == alpn => {
                self.hub_connect_failed(&node.bytes, reason == pinc_core::ConnectFailure::Denied);
                self.io.emit(NodeEvent::Endpoint(ev));
            }
            Event::Closed { session, reason } if self.io.sess.contains_key(&session) => {
                self.hub_closed(now, session, reason);
                self.io.emit(NodeEvent::Endpoint(ev));
            }
            Event::PeerAwake { session } if self.io.is_hub && self.io.sess.contains_key(&session) => {
                if let Some(peer) = self.io.sess.get(&session).map(|s| s.peer) {
                    let full = self.io.full_id(&peer);
                    self.io.notice(crate::relay::MemberNotice::Awake(full));
                }
                self.io.emit(NodeEvent::Endpoint(ev));
            }
            Event::StreamOpened { session, stream } if self.io.sess.contains_key(&session) => {
                self.hub_stream_opened(session, stream);
            }
            Event::StreamReadable { session, stream } if self.io.sess.contains_key(&session) => {
                self.hub_readable(now, session, stream);
            }
            Event::StreamWritable { session, stream } if self.io.sess.contains_key(&session) => {
                self.io.flush(session, stream);
                // A hub that kept its place in a topic's log for this subscriber goes on from it, and a publisher
                // hands its hub the publishes that waited for room.
                if let Some(peer) = self.io.sess.get(&session).map(|s| s.peer) {
                    let now = self.io.now;
                    let (t, mut h) = self.bc_host();
                    t.peer_writable(&mut h, now, &peer);
                }
            }
            Event::StreamReset { session, stream, .. } | Event::StreamStopped { session, stream, .. }
                if self.io.sess.contains_key(&session) =>
            {
                self.hub_stream_gone(session, stream);
            }
            // The hub streams are opened by the duty pass and the dial, which try again on their own, and the hub
            // protocol has no use for datagrams.
            Event::OpenReady { session } | Event::DatagramReceived { session }
                if self.io.sess.contains_key(&session) => {}
            Event::AcpCheck { check, node, .. } if self.io.revoked.contains(&node.bytes) => {
                // A revoked peer is refused here; the application never hears of the check.
                let _ = self.io.cmd(Command::AcpAnswer { check, allow: false });
            }
            other => self.io.emit(NodeEvent::Endpoint(other)),
        }
    }

    // ---------------------------------------------------------------- sessions

    /// Whether the session table can record `session` of `peer`. A link to a hub may take any free entry, a member's
    /// session only one the room kept for the hub links leaves. One it cannot record is closed before it touches
    /// anything, as a layer's is: unrecorded, its streams would be taken for the application's.
    fn admit(&mut self, session: SessionId, peer: &NodeId) -> bool {
        let reserve = if self.io.is_hub_id(peer) {
            0
        } else {
            self.io.hub_reserve()
        };
        let used = self.io.sess.len().saturating_add(self.io.held.len());
        if used.saturating_add(reserve) < TABLE_MAX || self.io.sess.contains_key(&session) {
            return true;
        }
        self.io.shed(session);
        false
    }

    /// Make `session` the current session of `peer`.
    fn attach(&mut self, now: Nanos, session: SessionId, peer: NodeId, incoming: bool) {
        if self.io.sess.len() < TABLE_MAX {
            self.io.sess.insert(session, Sess { peer, incoming });
        }
        if self.io.links.len() < TABLE_MAX || self.io.links.contains_key(&peer) {
            self.io.links.insert(
                peer,
                Link {
                    conn: Some(session),
                    out: None,
                    fan: None,
                    opened: now,
                },
            );
        }
        self.io.trace(NodeTrace::SessionUp {
            peer: tag(&peer),
            incoming: u64::from(incoming),
        });
    }

    /// Our dial of `node` reached a session.
    fn hub_connected(&mut self, now: Nanos, session: SessionId, node: &pinc_crypto::NodeId) {
        let peer = node.bytes;
        self.io.learn_alg(node);
        self.io.connecting.remove(&peer);
        if !self.admit(session, &peer) {
            // The session table has no room for the link: redial after the backoff a closed session gets, not on
            // every duty pass.
            self.io.backoff(&peer);
            return;
        }
        if let Some(cur) = self.io.links.get(&peer).and_then(|l| l.conn) {
            // The peer dialed us at the same time. Both ends keep the session the lower id dialed.
            if self.io.me < peer && self.io.sess.get(&cur).is_some_and(|s| s.incoming) {
                self.close_duplicate(now, cur, &peer);
            } else {
                self.close_duplicate(now, session, &peer);
                return;
            }
        }
        self.attach(now, session, peer, false);
        if let Some(s) = self.io.open_stream_at(session, HUB_URGENCY) {
            if let Some(l) = self.io.links.get_mut(&peer) {
                l.out = Some(s);
            }
            self.io.flush_queue(&peer, session, s);
        }
        let (m, mut h) = self.mem_host();
        m.session_up(&mut h, now, &peer, false);
    }

    /// A peer dialed us. On a hub that holds members, a member's session waits for the host's release.
    fn hub_incoming(&mut self, now: Nanos, session: SessionId, node: &pinc_crypto::NodeId) {
        let peer = node.bytes;
        self.io.learn_alg(node);
        if !self.admit(session, &peer) {
            return;
        }
        if self.io.hold_members && self.io.is_hub && !self.io.is_hub_id(&peer) {
            // A held session takes a place of the table `admit` counted.
            self.io.held.insert(session, *node);
            return;
        }
        self.hub_attach(now, session, node);
    }

    /// Take up a session a peer dialed: it becomes the peer's link and membership hears of it.
    fn hub_attach(&mut self, now: Nanos, session: SessionId, node: &pinc_crypto::NodeId) {
        let peer = node.bytes;
        let role = if self.io.is_hub_id(&peer) {
            Role::Hub
        } else {
            Role::Member
        };
        let _ = self.io.cmd(Command::SetRole { session, role });
        if self.io.links.get(&peer).and_then(|l| l.conn) == Some(session) {
            return;
        }
        if let Some(l) = self.io.links.get(&peer).copied()
            && let Some(cur) = l.conn
        {
            if self.io.is_hub_id(&peer) && self.io.sess.get(&cur).is_some_and(|s| !s.incoming) {
                // Both hubs dialed at once. Both ends keep the session the lower id dialed.
                if self.io.me < peer {
                    self.close_duplicate(now, session, &peer);
                    return;
                }
                self.close_duplicate(now, cur, &peer);
            }
            // The newest session of a peer supersedes the old one (it restarted or rebound): what was queued for the
            // old write stream is dropped; the old session stays readable until it closes.
            self.forget_writers(&l);
        }
        self.io.connecting.remove(&peer);
        self.attach(now, session, peer, true);
        let (m, mut h) = self.mem_host();
        m.session_up(&mut h, now, &peer, true);
        self.floor_push(session, &peer);
    }

    /// On a hub, hold each member's hub session it accepts from now on: the session stays up, but the node does not
    /// attach it, tell membership, or read its streams until [`Node::release_held`] releases it. The host closes a
    /// session it does not release. Sessions of other hubs are never held. Off by default.
    pub fn hold_members(&mut self, on: bool) {
        self.io.hold_members = on;
    }

    /// Whether `session` is a member's hub session this node holds.
    pub fn is_held(&self, session: SessionId) -> bool {
        self.io.held.contains_key(&session)
    }

    /// Release the held `session`: the node attaches it as it attaches a member's session that is not held. What the
    /// peer wrote meanwhile is read once it writes again. False if the session is not held (it closed, or was
    /// released).
    pub fn release_held(&mut self, now: Nanos, session: SessionId) -> bool {
        let Some(node) = self.io.held.remove(&session) else {
            return false;
        };
        self.begin(now);
        self.hub_attach(now, session, &node);
        self.settle(now);
        true
    }

    /// `FLOOR_PUSH`: a hub that accepted a member's session opens its own write stream and sends the replay floor at
    /// once, in the flight that answers the dial.
    fn floor_push(&mut self, session: SessionId, peer: &NodeId) {
        if !self.io.is_hub || self.io.is_hub_id(peer) || self.io.revoked.contains(peer) {
            return;
        }
        if self.io.links.get(peer).and_then(|l| l.conn) != Some(session) {
            return;
        }
        let Some(s) = self.io.open_stream_at(session, HUB_URGENCY) else {
            return;
        };
        if let Some(l) = self.io.links.get_mut(peer) {
            l.out = Some(s);
        }
        self.io.flush_queue(peer, session, s);
        let (m, mut h) = self.mem_host();
        m.push_floor(&mut h, peer);
    }

    /// Close a session that duplicates the one in use. It is remembered as a hub-protocol session so its close is
    /// recognised, and it never becomes the peer's current session.
    fn close_duplicate(&mut self, _now: Nanos, session: SessionId, peer: &NodeId) {
        if self.io.sess.len() < TABLE_MAX && !self.io.sess.contains_key(&session) {
            self.io.sess.insert(
                session,
                Sess {
                    peer: *peer,
                    incoming: false,
                },
            );
        }
        self.io.shed(session);
        self.io.trace(NodeTrace::DuplicateClosed { peer: tag(peer) });
    }

    /// Drop what a link's write streams still hold.
    fn forget_writers(&mut self, l: &Link) {
        let Some(conn) = l.conn else { return };
        for s in [l.out, l.fan].into_iter().flatten() {
            if let Some(st) = self.io.strm.get_mut(&(conn, s)) {
                st.outb.clear();
                st.off = 0;
            }
        }
    }

    fn hub_connect_failed(&mut self, peer: &NodeId, denied: bool) {
        self.io.connecting.remove(peer);
        self.io.drop_queue(peer);
        if denied {
            self.io.deny_back(peer);
        } else {
            self.io.backoff(peer);
        }
    }

    fn hub_closed(&mut self, now: Nanos, session: SessionId, reason: EndReason) {
        let Some(s) = self.io.sess.remove(&session) else {
            return;
        };
        if self.io.is_hub && s.incoming && !self.io.is_hub_id(&s.peer) {
            let full = self.io.full_id(&s.peer);
            self.io.notice(crate::relay::MemberNotice::Gone(full));
        }
        self.io.drop_session_streams(session);
        let peer = s.peer;
        let code = close_code(reason);
        let Some(link) = self.io.links.get(&peer).copied().filter(|l| l.conn == Some(session)) else {
            return;
        };
        if self.io.is_hub
            && !self.io.is_hub_id(&peer)
            && code != LEAVE_CODE
            && let Some(alt) = self.survivor(now, &peer, session)
        {
            self.adopt(now, &peer, alt);
            return;
        }
        self.io.links.remove(&peer);
        self.io.trace(NodeTrace::SessionDown { peer: tag(&peer), code });
        let (m, mut h) = self.mem_host();
        m.session_down(&mut h, now, &peer, code);
        let hub = self.io.is_hub_id(&peer);
        if code == DENIED && hub && !self.io.is_hub {
            self.io.deny_back(&peer);
            self.io.emit(NodeEvent::HubRefused { hub: peer });
        } else if now.saturating_sub(link.opened) < SESSION_LIVED {
            self.io.backoff(&peer);
        } else {
            self.io.failed.remove(&peer);
        }
        if hub && !self.io.is_hub {
            self.next_duty = self.next_duty.min(now.saturating_add(REDIAL_SOON));
        }
    }

    /// The newest other session of `peer` that was heard within [`SURVIVOR`].
    fn survivor(&self, now: Nanos, peer: &NodeId, closed: SessionId) -> Option<SessionId> {
        self.io
            .sess
            .iter()
            .filter(|(sid, s)| s.peer == *peer && **sid != closed)
            .filter(|(sid, _)| {
                self.io
                    .ep
                    .stats(**sid)
                    .is_some_and(|st| now.saturating_sub(st.heard) < SURVIVOR)
            })
            .map(|(sid, _)| *sid)
            .next_back()
    }

    /// A hub makes `alt` the session of member `peer`: a fresh write stream, the view snapshot, and the ids of the
    /// recent log, since whatever went out on the closed session may be lost.
    pub(crate) fn adopt(&mut self, now: Nanos, peer: &NodeId, alt: SessionId) {
        let old = self.io.links.get(peer).copied();
        if let Some(l) = old {
            self.forget_writers(&l);
        }
        self.io.links.insert(
            *peer,
            Link {
                conn: Some(alt),
                out: None,
                fan: None,
                opened: old.map_or(now, |l| l.opened),
            },
        );
        if let Some(s) = self.io.open_stream_at(alt, HUB_URGENCY) {
            if let Some(l) = self.io.links.get_mut(peer) {
                l.out = Some(s);
            }
            self.io.flush_queue(peer, alt, s);
        }
        self.io.trace(NodeTrace::Adopted { peer: tag(peer) });
        let (m, mut h) = self.mem_host();
        m.snapshot_to(&mut h, now, peer);
        let (t, mut b) = self.bc_host();
        t.have_to(&mut b, now, peer, SURVIVOR_HAVE);
    }

    // ---------------------------------------------------------------- streams

    /// The peer opened a stream. If we have no write stream for it yet, answer on this one.
    fn hub_stream_opened(&mut self, session: SessionId, stream: StreamId) {
        let Some(peer) = self.io.sess.get(&session).map(|s| s.peer) else {
            return;
        };
        self.io.register_stream(session, stream);
        let Some(l) = self
            .io
            .links
            .get_mut(&peer)
            .filter(|l| l.conn == Some(session) && l.out.is_none())
        else {
            return;
        };
        l.out = Some(stream);
        self.io.flush_queue(&peer, session, stream);
    }

    /// The peer stopped or reset a stream: it is forgotten, so a session left without a write stream gets a fresh one
    /// from the duty pass, at a member toward a hub and at a hub toward a member alike.
    fn hub_stream_gone(&mut self, session: SessionId, stream: StreamId) {
        let Some(peer) = self.io.sess.get(&session).map(|s| s.peer) else {
            return;
        };
        self.io.drop_strm(session, stream);
        if let Some(l) = self.io.links.get_mut(&peer).filter(|l| l.conn == Some(session)) {
            if l.out == Some(stream) {
                l.out = None;
            }
            if l.fan == Some(stream) {
                l.fan = None;
            }
        }
    }

    /// Bytes arrived on a hub stream: collect them, parse the whole frames and hand them to membership.
    fn hub_readable(&mut self, now: Nanos, session: SessionId, stream: StreamId) {
        let Some(peer) = self.io.sess.get(&session).map(|s| s.peer) else {
            return;
        };
        self.io.register_stream(session, stream);
        // The hub follows the session a member writes on: answer on it.
        if self.io.is_hub && !self.io.is_hub_id(&peer) && self.io.links.get(&peer).and_then(|l| l.conn) != Some(session)
        {
            self.adopt(now, &peer, session);
        }
        let limit = self.io.max_frame.saturating_add(4);
        let mut broken = false;
        loop {
            let io = &mut self.io;
            let Some(chunk) = io.ep.read_chunk(session, stream).filter(|c| !c.is_empty()) else {
                break;
            };
            let n = chunk.len();
            let Some(st) = io.strm.get_mut(&(session, stream)) else {
                broken = true;
                break;
            };
            st.inb.extend_from_slice(chunk);
            let consumed = io.cmd(Command::Consume { session, stream, n }).is_ok();
            // Whole frames leave the buffer as they are read, however much the stream had ready (a burst, or
            // everything behind a lost packet at once): what stays is the start of one frame, and a start longer
            // than a frame is not one.
            if !self.parse_stream(now, session, stream, &peer) {
                broken = true;
                break;
            }
            match self.io.strm.get(&(session, stream)) {
                Some(st) if st.inb.len() > limit => {
                    broken = true;
                    break;
                }
                Some(_) if consumed => {}
                // The stream ended while its frames were handled, or the transport refused the consume.
                _ => break,
            }
        }
        if broken {
            let _ = self.io.cmd(Command::Reset {
                session,
                stream,
                error: 1,
            });
            self.io.drop_strm(session, stream);
            self.io.trace(NodeTrace::StreamReset { peer: tag(&peer) });
        }
    }

    /// Hand the whole frames in the stream's buffer to membership, all of them: membership takes a bounded number
    /// per call, so it is asked again while it used some and bytes are left. False if the framing broke.
    fn parse_stream(&mut self, now: Nanos, session: SessionId, stream: StreamId, peer: &NodeId) -> bool {
        loop {
            let Some(mut buf) = self
                .io
                .strm
                .get_mut(&(session, stream))
                .map(|s| core::mem::take(&mut s.inb))
            else {
                return true;
            };
            let (m, mut h) = self.mem_host();
            let used = m.on_bytes(&mut h, now, peer, &buf);
            buf.drain(..used.unwrap_or(0).min(buf.len()));
            let more = used.is_ok_and(|u| u > 0) && !buf.is_empty();
            let Some(st) = self.io.strm.get_mut(&(session, stream)) else {
                return true;
            };
            st.inb = buf;
            if used.is_err() {
                return false;
            }
            if !more {
                return true;
            }
        }
    }
}
