//! The two resumption settings of the builder, seen from the application: how long after its full handshake a session
//! may be resumed, and whether an endpoint gives tickets at all.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::needless_continue)]

#[macro_use]
mod pinc_common;

use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use pinc::Builder;
use pinc_common::{ECHO, builder, serve_conn, within};

/// Dial `$to` from `$from`, get an echo and close; whether the session resumed.
macro_rules! ping {
    ($from:ident, $to:ident) => {{
        let conn = $from.connect($to.addr(), ECHO).await.unwrap();
        let (mut tx, mut rx) = conn.open_bi().await.unwrap();
        tx.write_all(b"ping").await.unwrap();
        tx.finish().await.unwrap();
        let mut got = [0u8; 4];
        rx.read_exact(&mut got).await.unwrap();
        assert_eq!(&got, b"ping");
        let resumed = conn.resumed();
        conn.close(0).await;
        let _ = conn.closed().await;
        resumed
    }};
}

/// Drive the endpoint and echo on every session it accepts; `$ended` counts those that ended.
macro_rules! serve {
    ($ep:ident, $ended:ident) => {
        let (run, acc) = ($ep.clone(), $ep.clone());
        let $ended = Rc::new(Cell::new(0));
        let ended = Rc::clone(&$ended);
        let _run = nuclei::spawn_local(async move { run.run().await });
        let _serve = nuclei::spawn_local(async move {
            while let Some(inc) = acc.accept().await {
                let ended = Rc::clone(&ended);
                nuclei::spawn_local(async move {
                    serve_conn(inc.into_connection()).await;
                    ended.set(ended.get() + 1);
                })
                .detach();
            }
        });
    };
}

/// Dial a peer once and then once after each wait of `waits`, closing every session before the next dial. Returns
/// whether each redial resumed.
async fn redials(client: Builder, server: Builder, waits: &[Duration]) -> Vec<bool> {
    let server = lo_endpoint!(server.alpn(ECHO));
    let client = lo_endpoint!(client);
    serve!(server, _ended);
    let drive = client.clone();
    let _drive = nuclei::spawn_local(async move { drive.run().await });
    let mut resumed = Vec::new();
    for wait in std::iter::once(&Duration::ZERO).chain(waits) {
        nuclei::time::sleep(*wait).await;
        resumed.push(ping!(client, server));
    }
    assert!(!resumed.remove(0), "the first dial has no ticket");
    resumed
}

#[nuclei::test]
async fn an_endpoint_that_gives_no_ticket_is_never_resumed() {
    within(30, async {
        let now = [Duration::ZERO; 2];
        assert_eq!(redials(builder(), builder(), &now).await, [true, true]);
        assert_eq!(
            redials(builder(), builder().tickets_per_session(0), &now).await,
            [false, false]
        );
        // The dialing side's own count is about the tickets it gives, not the ones it uses.
        assert_eq!(
            redials(builder().tickets_per_session(0), builder(), &now).await,
            [true, true]
        );
        // Under a second is no lifetime at all, on either side.
        let none = || builder().ticket_lifetime(Duration::from_millis(999));
        assert_eq!(redials(builder(), none(), &now).await, [false, false]);
        assert_eq!(redials(none(), builder(), &now).await, [false, false]);
    })
    .await;
}

/// The dialing side of a session gives the other a ticket as well, to dial back with, unless its own count is 0.
#[nuclei::test]
async fn a_dialed_endpoint_dials_back_with_the_ticket_the_dialer_gave_it() {
    within(30, async {
        for (dialer, want) in [(builder(), true), (builder().tickets_per_session(0), false)] {
            let a = lo_endpoint!(dialer.alpn(ECHO));
            let b = lo_endpoint!(builder().alpn(ECHO));
            serve!(a, _a_ended);
            serve!(b, b_ended);
            assert!(!ping!(a, b), "the first dial has no ticket");
            // A dial while the closed session is still there would be handed that one.
            while b_ended.get() == 0 {
                nuclei::time::sleep(Duration::from_millis(1)).await;
            }
            assert_eq!(ping!(b, a), want);
        }
    })
    .await;
}

/// The lifetime counts from the full handshake: a redial inside it does not make the next one's longer, whichever side
/// has the short setting.
#[nuclei::test]
async fn a_redial_past_the_ticket_lifetime_is_a_full_handshake_however_often_it_resumed() {
    within(30, async {
        let short = || builder().ticket_lifetime(Duration::from_secs(4));
        // Two redials inside the four seconds, one after them; the last starts a new chain.
        let waits = [0, 1500, 3000, 0].map(Duration::from_millis);
        for (client, server) in [(builder(), short()), (short(), builder())] {
            assert_eq!(redials(client, server, &waits).await, [true, true, false, true]);
        }
    })
    .await;
}
