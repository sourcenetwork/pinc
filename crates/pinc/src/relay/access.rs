//! The access policy: who may hold a carrier, and the quota each member is charged against.
//!
//! The relay asks once per carrier, after the handshake has shown which node opened it and before the carrier is
//! admitted, and for the quota once per hub session, when the node's endpoint accepts the member's session. The
//! answers come from the embedder's own state; the relay never holds a lock or a borrow of the embedder across a call.
//! To withdraw a right later, the embedder calls `Part::close_carrier`; to change a member's quota while its carrier or
//! hub session is open, `Part::refresh_quota`.

use pinc_connect::relay::Quota;
use pinc_crypto::NodeId;

/// Decides which nodes may hold a carrier, and what each may relay.
pub trait Access {
    /// Whether `node`, whose handshake has just finished, may hold a carrier. A refusal closes the carrier and counts it
    /// in `Stats::carriers_denied`.
    fn admit(&mut self, node: &NodeId) -> bool;

    /// The quota of `node`: asked for its carrier after [`Access::admit`] admitted it, for its hub session when the
    /// endpoint accepts it (what it uploads through the tunnel is charged against it), and again at
    /// `Part::refresh_quota`. `None`, the default, charges the node against the relay-wide `Limits::quota`. A quota
    /// given for an open session applies from its next byte window (`pinc_connect::relay::members`).
    fn quota(&mut self, node: &NodeId) -> Option<Quota> {
        let _ = node;
        None
    }
}

/// Every node that proves its identity may hold a carrier, under the relay-wide quota.
#[derive(Debug, Clone, Copy, Default)]
pub struct AllowAll;

impl Access for AllowAll {
    fn admit(&mut self, _: &NodeId) -> bool {
        true
    }
}
