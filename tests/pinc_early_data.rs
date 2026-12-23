//! What a redial that resumes puts on the wire before its peer answered, seen from the application: with the builder's
//! defaults only the handshake, and with early data turned on the first message too.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::needless_continue)]

#[macro_use]
mod pinc_common;

use std::net::SocketAddr;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use pinc::{Builder, NodeAddr};
use pinc_common::{ECHO, lo, serve_conn, within};
use pinc_transport::packet::LongType;

/// Dial a peer twice, writing a message on the redial as soon as it is handed over, and return how many 0-RTT packets
/// the dialing endpoint sent.
async fn early_packets_of_a_redial(client: Builder, server: Builder) -> usize {
    let ep = lo_endpoint!(server.alpn(ECHO));
    let to: NodeAddr = ep.addr();
    let (run, acc) = (ep.clone(), ep);
    let _peer = nuclei::spawn_local(async move {
        let serve = async move {
            while let Some(inc) = acc.accept().await {
                nuclei::spawn_local(serve_conn(inc.into_connection())).detach();
            }
        };
        nuclei::select! {
            _r = run.run() => {},
            () = serve => {},
        }
    });
    let early = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&early);
    let sock = Arc::new(nuclei::Handle::<std::net::UdpSocket>::bind(lo()).await.unwrap());
    let (r, s) = (Arc::clone(&sock), Arc::clone(&sock));
    let client = client
        .local_addr(sock.local_addr().unwrap())
        .build(
            async move |buf: &mut [u8]| r.recv_from(buf).await,
            async move |pkt: &[u8], to: SocketAddr| {
                let n = pinc_tests::long_types(pkt)
                    .iter()
                    .filter(|t| **t == LongType::ZeroRtt)
                    .count();
                count.fetch_add(n, Ordering::Relaxed);
                s.send_to(pkt, to).await
            },
            async |at: Instant| nuclei::time::sleep_until_precise(at).await,
        )
        .unwrap();
    let drive = client.clone();
    let _drive = nuclei::spawn_local(async move { drive.run().await });
    for redial in [false, true] {
        let conn = client.connect(to.clone(), ECHO).await.unwrap();
        let (mut tx, mut rx) = conn.open_bi().await.unwrap();
        tx.write_all(b"ping").await.unwrap();
        tx.finish().await.unwrap();
        let mut got = [0u8; 4];
        rx.read_exact(&mut got).await.unwrap();
        assert_eq!(&got, b"ping");
        assert_eq!(conn.resumed(), redial);
        conn.close(0).await;
        let _ = conn.closed().await;
    }
    early.load(Ordering::Relaxed)
}

#[nuclei::test]
async fn a_redial_sends_no_early_data_unless_the_builder_turned_it_on() {
    within(30, async {
        let (off, on) = (pinc_common::builder, || pinc_common::builder().early_data(true));
        assert_eq!(early_packets_of_a_redial(off(), off()).await, 0);
        assert_eq!(early_packets_of_a_redial(off(), on()).await, 0);
        // The message leaves with the Hello; a peer that left the setting alone refuses it and is sent it again.
        assert!(early_packets_of_a_redial(on(), on()).await > 0);
        assert!(early_packets_of_a_redial(on(), off()).await > 0);
    })
    .await;
}
