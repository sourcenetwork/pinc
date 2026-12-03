//! Trace generation for the quota of each relay member: seeded random runs of the real `Relay` of `pinc-connect`
//! through its public calls, recorded as ndjson (`connect_quota.ndjson`) for the TLA+ trace check
//! (`TraceConnectRelayQuota.tla`, over the operators of `ConnectRelayQuotaOps.tla`).
//!
//! A run is one relay of two session slots and three nodes, whose relay-wide quota is 2 bytes per 2 s window and 4 s
//! sessions. Calls: a carrier opened under the relay-wide quota (`carrier_opened`) or under a quota of the host's
//! (`carrier_opened_with`: smaller, equal or larger in each field), a close of the current or a stale session, a quota
//! set for an open or an absent node (`set_quota`), a frame of 1 to 4 bytes on the current or a stale session, a UDP
//! session registered with a quota (`udp_opened`), heard (`udp_heard`) or ended (`udp_gone`), an SPU datagram of 1 to 4
//! bytes through the tunnel (`datagram`), and the timer (`handle_timeout`). The clock moves on by 0 to 3 s between
//! calls, in whole seconds (the trace's unit). After every call the counters of the three nodes' carriers and UDP
//! sessions are recorded (`usage`); the test checks by itself that `members` lists exactly the sessions `usage` answers
//! for, with the same counters.
//! The trace is written to the directory in `PINC_TRACE_DIR` when it is set; otherwise nothing is written.
#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    clippy::many_single_char_names,
    clippy::too_many_lines,
    clippy::similar_names,
    unreachable_pub
)]

use pinc_connect::carrier::Frame;
use pinc_connect::relay::datagram::Datagram;
use pinc_connect::relay::{Config, Effect, Quota, Reject, Relay, SessionId, Sink, Usage, Via};
use pinc_crypto::{IdentityAlg, NodeId};
use pinc_tests::SplitMix64;

const SEC: u64 = 1_000_000_000;
const NODES: u8 = 3;

struct Null;

impl Sink for Null {
    fn emit(&mut self, _: Effect<'_>) {}
}

fn node(tag: u8) -> NodeId {
    NodeId {
        alg: IdentityAlg::Ed25519,
        bytes: [tag; 32],
    }
}

const fn quota(b: u64, w: u64, s: u64) -> Quota {
    Quota {
        bytes: b,
        window_ns: w * SEC,
        session_ns: s * SEC,
    }
}

const BASE: Quota = quota(2, 2, 4);
const QUOTAS: [Quota; 4] = [quota(1, 1, 2), BASE, quota(3, 3, 6), quota(4, 2, 3)];

fn q_json(q: &Quota) -> String {
    format!("[{},{},{}]", q.bytes, q.window_ns / SEC, q.session_ns / SEC)
}

fn usage_json(u: Option<Usage>) -> String {
    u.map_or_else(
        || r#"{"p":false}"#.to_owned(),
        |u| {
            assert_eq!(u.window_start % SEC, 0);
            format!(
                r#"{{"p":true,"since":{},"ws":{},"wb":{},"q":{},"nx":{},"tot":{},"rf":{}}}"#,
                u.since / SEC,
                u.window_start / SEC,
                u.window_bytes,
                q_json(&u.quota),
                q_json(&u.next),
                u.total_bytes,
                u.refused
            )
        },
    )
}

fn view(r: &Relay<2, 2, 2, 64>) -> String {
    let mut listed = 0;
    for (n, via, u) in r.members() {
        assert_eq!(r.usage(n, via), Some(u), "members and usage disagree");
        listed += 1;
    }
    let parts: Vec<String> = (1..=NODES)
        .map(|k| {
            let c = usage_json(r.usage(&node(k), Via::Carrier));
            let t = usage_json(r.usage(&node(k), Via::Tunnel));
            format!(r#"{{"c":{c},"t":{t}}}"#)
        })
        .collect();
    assert_eq!(
        listed,
        parts.iter().map(|p| p.matches(r#""p":true"#).count()).sum::<usize>()
    );
    format!("[{}]", parts.join(","))
}

fn run(seed: u64, out: &mut Vec<String>, seen: &mut [bool; 9]) {
    let mut rng = SplitMix64::traced(seed);
    let mut cfg = Config::new(node(9), seed);
    cfg.quota = BASE;
    let mut r: Relay<2, 2, 2, 64> = Relay::new(cfg);
    let mut sids: [Option<SessionId>; NODES as usize + 1] = [None; NODES as usize + 1];
    out.push(format!(r#"{{"t":"q","op":"new","post":{}}}"#, view(&r)));
    let mut t = 0u64;
    let packet = [0u8; 4];
    let src = "192.0.2.1:9".parse().unwrap();
    for _ in 0..80 {
        t += rng.next_u64() % 4;
        let now = t * SEC;
        let k = (rng.next_u64() % u64::from(NODES)) as u8 + 1;
        let n = node(k);
        let line = match rng.next_u64() % 15 {
            0 | 1 => {
                let pick = rng.next_u64() % 5;
                let (q, res) = if pick == 4 {
                    (BASE, r.carrier_opened(now, n, &mut Null))
                } else {
                    let q = QUOTAS[pick as usize];
                    (q, r.carrier_opened_with(now, n, q, &mut Null))
                };
                let res = match res {
                    Ok(sid) => {
                        sids[k as usize] = Some(sid);
                        "ok"
                    }
                    Err(Reject::SessionsFull) => {
                        seen[0] = true;
                        "full"
                    }
                    Err(e) => panic!("{e:?}"),
                };
                format!(r#""op":"open","n":{k},"q":{},"res":"{res}""#, q_json(&q))
            }
            2 => {
                let sid = sids[k as usize].map_or(0, |s| s.0.saturating_sub(rng.next_u64() % 2));
                r.carrier_closed(now, &n, SessionId(sid), &mut Null);
                format!(r#""op":"close","n":{k},"sid":{sid}"#)
            }
            3 => {
                let q = QUOTAS[(rng.next_u64() % 4) as usize];
                let ok = r.set_quota(&n, q);
                seen[1] |= ok;
                format!(r#""op":"set","n":{k},"q":{},"ok":{ok}"#, q_json(&q))
            }
            4..=7 => {
                let len = (rng.next_u64() % 4) as usize + 1;
                let sid = sids[k as usize].map_or(0, |s| s.0.saturating_sub(rng.next_u64() % 4 / 3));
                let frame = Frame::SelfSend { packet: &packet[..len] };
                let res = match r.carrier_frame(now, &n, SessionId(sid), &frame, &mut Null) {
                    Ok(()) => {
                        seen[2] = true;
                        "ok"
                    }
                    Err(Reject::Quota) => {
                        seen[3] = true;
                        "quota"
                    }
                    Err(Reject::StaleSession) => "stale",
                    Err(e) => panic!("{e:?}"),
                };
                format!(r#""op":"frame","n":{k},"sid":{sid},"len":{len},"res":"{res}""#)
            }
            10 => {
                let q = QUOTAS[(rng.next_u64() % 4) as usize];
                let res = match r.udp_opened(now, &n, q, &mut Null) {
                    Ok(()) => "ok",
                    Err(Reject::SessionsFull) => {
                        seen[6] = true;
                        "full"
                    }
                    Err(e) => panic!("{e:?}"),
                };
                format!(r#""op":"uopen","n":{k},"q":{},"res":"{res}""#, q_json(&q))
            }
            11 => {
                r.udp_gone(&n);
                format!(r#""op":"ugone","n":{k}"#)
            }
            12 => {
                let res = match r.udp_heard(now, &n, &mut Null) {
                    Ok(()) => "ok",
                    Err(Reject::SessionsFull) => "full",
                    Err(e) => panic!("{e:?}"),
                };
                format!(r#""op":"heard","n":{k},"res":"{res}""#)
            }
            13 => {
                let len = (rng.next_u64() % 4) as usize + 1;
                let d = Datagram::Spu {
                    dst: node(8),
                    flag: 0,
                    packet: &packet[..len],
                };
                let mut buf = [0u8; 64];
                let size = d.encode(&mut buf).unwrap();
                let res = if let Err(Reject::Quota) = r.datagram(now, src, Some(&n), &buf[..size], &mut Null) {
                    seen[8] = true;
                    "quota"
                } else {
                    seen[7] |= r.usage(&n, Via::Tunnel).is_some();
                    "ok"
                };
                format!(r#""op":"spu","n":{k},"len":{len},"res":"{res}""#)
            }
            _ => {
                let before = r.sessions();
                r.handle_timeout(now, &mut Null);
                seen[4] |= r.sessions() < before;
                r#""op":"time""#.to_owned()
            }
        };
        seen[5] |= r.members().any(|(_, _, u)| u.quota != u.next);
        out.push(format!(r#"{{"t":"q",{line},"at":{t},"post":{}}}"#, view(&r)));
    }
}

#[test]
fn relay_member_quotas_match_the_model() {
    let mut out = Vec::new();
    let mut seen = [false; 9];
    for seed in 0..64 {
        run(seed, &mut out, &mut seen);
    }
    for (i, what) in [
        "a full session table",
        "a quota set",
        "an accepted frame",
        "a refused frame",
        "a session expired",
        "a quota waiting for the next window",
        "a full UDP table",
        "a charged tunnel upload",
        "a refused tunnel upload",
    ]
    .iter()
    .enumerate()
    {
        assert!(seen[i], "no run reached {what}");
    }
    if let Ok(dir) = std::env::var("PINC_TRACE_DIR") {
        std::fs::create_dir_all(&dir).unwrap();
        let mut body = out.join("\n");
        body.push('\n');
        std::fs::write(std::path::Path::new(&dir).join("connect_quota.ndjson"), body).unwrap();
    }
}
