//! A hub's access hook holding a member's hub session (`Admission::hold`, `Builder::admission_hold`): the held member
//! gets nothing through the hub and its messages reach nobody, the hub reaches it over the held session, and
//! `admission_changed` admits it at once, with no refusal and so no backoff; a hold that runs out is a refusal, and a
//! member hears which hub refused it (`Event::HubRefused`).
#![allow(
    clippy::semicolon_if_nothing_returned,
    clippy::items_after_statements,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing
)]

#[macro_use]
mod pinc_common;

use std::cell::Cell;
use std::net::SocketAddr;
use std::rc::Rc;
use std::time::{Duration, Instant};

use pinc::{Admission, Direction, Event, NodeId, Relay};
use pinc_common::{ECHO, serve_conn, within};
use pinc_node::HUB_ALPN;

/// The hub's hook: `held` may use every protocol but the hub's (none when `all`) until `proven` is set, and its hub
/// session is held meanwhile when `holds`; everyone else is admitted.
#[derive(Clone)]
struct Proof {
    held: NodeId,
    proven: Rc<Cell<bool>>,
    holds: bool,
    all: bool,
}

impl Admission for Proof {
    fn admit(&self, peer: &NodeId, alpn: &[u8], _dir: Direction) -> bool {
        *peer != self.held || (alpn != HUB_ALPN && !self.all) || self.proven.get()
    }

    fn hold(&self, peer: &NodeId) -> bool {
        self.holds && *peer == self.held
    }
}

fn run(ep: &(impl Clone + 'static + RunHandle)) {
    let e = ep.clone();
    nuclei::spawn_local(async move { e.run_forever().await }).detach();
}

/// What the tests need of an endpoint to drive it.
trait RunHandle {
    async fn run_forever(&self);
}

impl<H: pinc::Hosted + 'static, D: pinc::Discovery + 'static> RunHandle for pinc::Endpoint<H, D> {
    async fn run_forever(&self) {
        let _ = self.run().await;
    }
}

fn hub_relay(addr: SocketAddr, id: NodeId) -> Relay {
    Relay::new(id).with_udp(addr)
}

/// What one endpoint heard within `ms`: the payloads of the messages of `topic` from `origin`, and whether a hub
/// refused it.
macro_rules! heard {
    ($ep:expr, $topic:expr, $origin:expr, $ms:expr) => {{
        let ep = $ep.clone();
        let mut got: Vec<Vec<u8>> = Vec::new();
        let mut refused = false;
        let _ = nuclei::time::timeout(Duration::from_millis($ms), async {
            loop {
                match ep.event().await {
                    Some(Event::Message {
                        topic, origin, payload, ..
                    }) if topic == $topic && origin == $origin => got.push(payload),
                    Some(Event::HubRefused { .. }) => refused = true,
                    Some(_) => {}
                    None => break,
                }
            }
        })
        .await;
        (got, refused)
    }};
}

#[nuclei::test]
async fn a_held_member_gets_nothing_through_the_hub_and_is_admitted_at_once_when_the_hook_admits_it() {
    let d_id = pinc::Identity::from_seed(&[4; 32]).unwrap().node_id();
    let proven = Rc::new(Cell::new(false));
    let hook = Proof {
        held: d_id,
        proven: Rc::clone(&proven),
        holds: true,
        all: false,
    };
    let hub = lo_endpoint!(
        pinc_common::builder()
            .seed(&[10; 32])
            .unwrap()
            .hub()
            .admission_hold(Duration::from_secs(60))
            .acp(hook)
    );
    run(&hub);
    let relay = hub_relay(hub.local_addr(), hub.id());
    let a = lo_endpoint!(pinc_common::builder().seed(&[1; 32]).unwrap().relays([relay]));
    let c = lo_endpoint!(pinc_common::builder().seed(&[3; 32]).unwrap().relays([relay]));
    let d = lo_endpoint!(
        pinc_common::builder()
            .seed(&[4; 32])
            .unwrap()
            .alpn(ECHO)
            .relays([relay])
    );
    run(&a);
    run(&c);
    run(&d);
    let server = d.clone();
    nuclei::spawn_local(async move {
        while let Some(i) = server.accept().await {
            nuclei::spawn_local(serve_conn(i.into_connection())).detach();
        }
    })
    .detach();
    within(120, async {
        c.join(b"t", &[]).await.unwrap();
        d.join(b"t", &[]).await.unwrap();
        a.join(b"u", &[]).await.unwrap();
        // C, admitted, hears A; D, held, hears nothing.
        let mut c_got = false;
        let mut d_refused = false;
        for _ in 0..60 {
            a.publish(b"t", b"hello", None).await.unwrap();
            let (got, _) = heard!(c, b"t", a.id(), 200);
            c_got |= !got.is_empty();
            let (got, refused) = heard!(d, b"t", a.id(), 50);
            assert!(got.is_empty(), "a held member received a message");
            d_refused |= refused;
            if c_got {
                break;
            }
        }
        assert!(c_got, "the admitted member got the message");

        // D's session with the hub is up: the hub reaches D over it by its id alone, with no address.
        let conn = hub.connect(d_id, ECHO).await.expect("the hub reaches the held member");
        let (mut tx, mut rx) = conn.open_bi().await.unwrap();
        tx.write_all(b"prove it").await.unwrap();
        let mut back = [0u8; 8];
        rx.read_exact(&mut back).await.unwrap();
        assert_eq!(&back, b"prove it");

        // What D publishes reaches nobody, and A still reaches C only.
        for _ in 0..10 {
            d.publish(b"u", b"from d", None).await.unwrap();
            a.publish(b"t", b"again", None).await.unwrap();
            let (got, refused) = heard!(d, b"t", a.id(), 100);
            assert!(got.is_empty(), "a held member received a message");
            d_refused |= refused;
            let (got, _) = heard!(a, b"u", d_id, 50);
            assert!(got.is_empty(), "a held member's message was delivered");
        }

        // The proof landed: D hears the topic at once, on the session the hub held. A refused member waits 60 s
        // before it dials again, and one that gave up on a silent hub 6 s, then 2 s.
        proven.set(true);
        let admitted = Instant::now();
        hub.admission_changed(&d_id);
        let mut d_got = false;
        while !d_got && admitted.elapsed() < Duration::from_secs(20) {
            a.publish(b"t", b"admitted", None).await.unwrap();
            let (got, refused) = heard!(d, b"t", a.id(), 200);
            d_got = !got.is_empty();
            d_refused |= refused;
        }
        assert!(d_got, "the admitted member heard nothing");
        assert!(
            admitted.elapsed() < Duration::from_secs(3),
            "the member was not admitted on its held session: {:?}",
            admitted.elapsed()
        );
        assert!(!d_refused, "the held member was told of a refusal");
        let mut a_got = false;
        for _ in 0..60 {
            d.publish(b"u", b"from d", None).await.unwrap();
            a_got = !heard!(a, b"u", d_id, 200).0.is_empty();
            if a_got {
                break;
            }
        }
        assert!(a_got, "the admitted member's message reached nobody");
    })
    .await;
}

/// How long a hub of [`refused_by`] holds a member.
const BOUND: Duration = Duration::from_secs(5);

/// A hub whose hook refuses `who` the hub's protocol, or one that holds it for [`BOUND`] and refuses it every protocol
/// when `holds`; `who` joins. Returns the hub, the hubs `who` heard refuse it within 20 s and how long after it started
/// the first refusal came.
async fn refused_by(holds: bool) -> (NodeId, Vec<NodeId>, Duration) {
    let d_id = pinc::Identity::from_seed(&[4; 32]).unwrap().node_id();
    let hook = Proof {
        held: d_id,
        proven: Rc::new(Cell::new(false)),
        holds,
        all: holds,
    };
    let hub = pinc_common::builder().seed(&[10; 32]).unwrap().hub();
    let hub = if holds { hub.admission_hold(BOUND) } else { hub };
    let hub = lo_endpoint!(hub.acp(hook));
    run(&hub);
    let relay = hub_relay(hub.local_addr(), hub.id());
    let d = lo_endpoint!(pinc_common::builder().seed(&[4; 32]).unwrap().relays([relay]));
    let started = Instant::now();
    run(&d);
    let (hubs, after) = within(60, async {
        d.join(b"t", &[]).await.unwrap();
        let mut hubs = Vec::new();
        let _ = nuclei::time::timeout(Duration::from_secs(20), async {
            while let Some(e) = d.event().await {
                if let Event::HubRefused { hub } = e {
                    hubs.push(hub);
                    break;
                }
            }
        })
        .await;
        (hubs, started.elapsed())
    })
    .await;
    (hub.id(), hubs, after)
}

#[nuclei::test]
async fn a_member_the_hub_refuses_hears_which_hub_refused_it() {
    let (hub, refused, after) = refused_by(false).await;
    assert_eq!(refused, [hub]);
    assert!(after < BOUND, "the refused member was held: {after:?}");
}

#[nuclei::test]
async fn a_hold_that_runs_out_is_a_refusal_the_member_hears_of() {
    let (hub, refused, after) = refused_by(true).await;
    assert_eq!(refused, [hub]);
    assert!(
        after >= BOUND,
        "the member was refused before its hold ran out: {after:?}"
    );
}
