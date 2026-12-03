//! The quota of each member, from the access policy, and the counters of what each relayed.

use pinc_connect::relay::{Usage, Via};
use pinc_crypto::NodeId;
use pinc_keystore::KeyStore;

use super::Core;
use crate::relay::access::Access;

impl<S, K: KeyStore, A: Access> Core<S, K, A> {
    /// Ask the access policy for `node`'s quota again and charge its open carrier and its hub session against it from
    /// their next window. False, and the policy is not asked, if the node has neither.
    pub(crate) fn refresh_quota(&mut self, node: &NodeId) -> bool {
        if self.sm.usage(node, Via::Carrier).is_none() && self.sm.usage(node, Via::Tunnel).is_none() {
            return false;
        }
        let quota = self.access.quota(node).unwrap_or(self.limits.quota);
        self.sm.set_quota(node, quota)
    }

    /// The counters and quota of `node`'s session `via`, if it has one.
    pub(crate) fn usage(&self, node: &NodeId, via: Via) -> Option<Usage> {
        self.sm.usage(node, via)
    }

    /// Every open session of a member, with its counters and quota.
    pub(crate) fn members(&self) -> impl Iterator<Item = (&NodeId, Via, Usage)> {
        self.sm.members()
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, reason = "tests assert")]
mod tests {
    use alloc::rc::Rc;
    use core::cell::RefCell;
    use core::net::SocketAddr;

    use pinc_connect::relay::Quota;
    use pinc_crypto::IdentityAlg;
    use pinc_keystore::SoftwareStore;

    use super::*;
    use crate::carrier::CarrierKind;
    use crate::keys::Identity;
    use crate::relay::limits::Limits;

    const T0: u64 = 1_000_000_000_000;

    const TRUSTED: Quota = Quota {
        bytes: 1 << 30,
        ..Quota::DEFAULT
    };

    /// Admits everyone; node 1 gets `quota` while it is set, every other node the relay-wide quota.
    struct Policy {
        quota: Option<Quota>,
        asked: u32,
    }

    impl Access for Policy {
        fn admit(&mut self, _: &NodeId) -> bool {
            true
        }

        fn quota(&mut self, node: &NodeId) -> Option<Quota> {
            self.asked += 1;
            self.quota.filter(|_| *node == id(1))
        }
    }

    fn id(tag: u8) -> NodeId {
        NodeId {
            alg: IdentityAlg::Ed25519,
            bytes: [tag; 32],
        }
    }

    fn core(limits: Limits) -> Core<(), SoftwareStore, Policy> {
        let identity = Rc::new(RefCell::new(Identity::from_seed_with(&[7; 32], &[0; 32]).unwrap()));
        let local: SocketAddr = "192.0.2.1:4000".parse().unwrap();
        let policy = Policy {
            quota: Some(TRUSTED),
            asked: 0,
        };
        Core::new(identity, policy, &[], limits, Some(local), T0).unwrap()
    }

    fn open(core: &mut Core<(), SoftwareStore, Policy>, tag: u8) {
        let slot = core.add_conn((), CarrierKind::Tcp, T0).unwrap();
        core.on_open(slot, id(tag), T0);
    }

    #[test]
    fn a_carrier_is_charged_against_the_policys_quota_or_the_relay_wide_one() {
        let limits = Limits {
            quota: Quota {
                bytes: 1000,
                ..Quota::DEFAULT
            },
            ..Limits::default()
        };
        let mut core = core(limits);
        open(&mut core, 1);
        open(&mut core, 2);
        assert_eq!(core.usage(&id(1), Via::Carrier).unwrap().quota, TRUSTED);
        assert_eq!(core.usage(&id(2), Via::Carrier).unwrap().quota, limits.quota);
        assert_eq!(core.access.asked, 2);
        assert_eq!(core.members().count(), 2);
    }

    #[test]
    fn a_refresh_asks_the_policy_again_and_applies_from_the_next_window() {
        let limits = Limits::default();
        let mut core = core(limits);
        open(&mut core, 1);
        core.access.quota = None;
        assert!(core.refresh_quota(&id(1)));
        let u = core.usage(&id(1), Via::Carrier).unwrap();
        assert_eq!((u.quota, u.next), (TRUSTED, limits.quota));
        assert!(!core.refresh_quota(&id(3)), "a node with no carrier took a quota");
        assert_eq!(core.access.asked, 2, "the policy was asked for a node with no carrier");
    }
}
