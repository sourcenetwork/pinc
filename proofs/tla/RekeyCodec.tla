---------------------------- MODULE RekeyCodec ----------------------------
(***************************************************************************)
(* The REKEY body of pinc-security keyroll.rs (Rekey::write, read, encode  *)
(* and decode): one half of a message of the key roll. kind(1) says whose  *)
(* half it is: 2 the first and 3 the second half of a request, 4 the first *)
(* and 5 the second half of an answer. id(8) is the identifier of the      *)
(* request (an answer names the request it answers), then an answer has a  *)
(* varint switch_pn, then comes the half: REQHALF bytes of a request,      *)
(* ANSHALF of an answer. Kinds 0 and 1 were the X25519-only messages of    *)
(* older versions: they are refused like any unknown kind, so a peer that  *)
(* still sends them gets a clean close and not a wrong key. The varint is  *)
(* the Encode and Decode of Varint.tla on the machine words of U64.tla.    *)
(*                                                                         *)
(* RkEncode refuses a switch number of 2^63 or more (VarintOverflow);      *)
(* RkDecode is strict: an unknown kind, a short body and a trailing byte   *)
(* are refused, as is a bad varint (reported "varint", which the trace     *)
(* folds with "short" into one class).                                     *)
(*                                                                         *)
(* The code's lengths are REQHALF = 608 and ANSHALF = 560, checked by the  *)
(* trace validation (TraceKeyRoll.tla). The bytes of a half are only       *)
(* copied, so the model check runs with 15 and 5: as in the code, half a   *)
(* request is longer than half an answer with the longest switch number,   *)
(* so no body of one kind has the length of the other.                     *)
(*                                                                         *)
(* Checked (RekeyCodec.cfg) for every switch number boundary of every      *)
(* width (2^j - 1, 2^j, 2^j + 1), three halves, two identifiers and the    *)
(* four kinds:                                                             *)
(*   RoundTrip   decode (encode r) = r, and the lengths are right;         *)
(*   Unique      an accepted body re-encodes to itself, so each message    *)
(*               has exactly one accepted body;                            *)
(*   Strict      every cut of the body, a trailing byte, an unknown kind   *)
(*               (0 and 1 among them) and the kind of the other message (a *)
(*               request marked as an answer, or an answer as a request)   *)
(*               are refused.                                              *)
(* Lean counterpart: Pinc/KeyRoll.lean (decode_encode, encode_decode,      *)
(* encode_injective, the refusal theorems).                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS REQHALF, ANSHALF      \* the bytes of half a request and of half an answer

V == INSTANCE Varint WITH SmallMax <- 0, c <- 0
U == INSTANCE U64

\* 2, 3: the halves of a request; 4, 5: the halves of an answer
KindOf(r) == (IF r.ans THEN 4 ELSE 2) + (IF r.snd THEN 1 ELSE 0)

RkEncode(r) ==
    IF r.ans /\ ~U!Lt(r.spn, V!Limit) THEN [err |-> "overflow"]
    ELSE [err |-> "ok",
          bytes |-> <<KindOf(r)>> \o r.id \o (IF r.ans THEN V!Encode(r.spn, 16).bytes ELSE <<>>) \o r.half]

RkDecode(buf) ==
    IF Len(buf) = 0 THEN [err |-> "short"]
    ELSE IF buf[1] < 2 \/ buf[1] > 5 THEN [err |-> "kind"]
    ELSE IF Len(buf) - 1 < 8 THEN [err |-> "short"]
    ELSE LET answer == buf[1] >= 4
             rest == SubSeq(buf, 10, Len(buf))
             d == IF answer THEN V!Decode(rest) ELSE [kind |-> "ok", v |-> U!Zero, n |-> 0]
             n == IF answer THEN ANSHALF ELSE REQHALF
         IN IF d.kind # "ok" THEN [err |-> "varint"]
            ELSE LET half == SubSeq(rest, d.n + 1, Len(rest))
                 IN IF Len(half) < n THEN [err |-> "short"]
                    ELSE IF Len(half) > n THEN [err |-> "trailing"]
                    ELSE [err |-> "ok", ans |-> answer, snd |-> buf[1] % 2 = 1, id |-> SubSeq(buf, 2, 9), spn |-> d.v,
                          half |-> half]

(* ---- the checked domain ---- *)
\* what the bytes of a half may be: three patterns, cut to the length of the half
Fill(p, n) == [i \in 1..n |-> IF p = "zeros" THEN 0 ELSE IF p = "ones" THEN 255 ELSE i]
Patterns == {"zeros", "ones", "count"}
\* the quick profile (proofs/tla/quick): one pattern, the bytes of a half are only copied
PatternsQuick == {"count"}
Ids == {[i \in 1..8 |-> 0], [i \in 1..8 |-> 255 - i]}
(* the widths around every varint length boundary (2^(7k) - 1, 2^(7k), 2^(7k) + 1), 2^63 and 2^64 included *)
Widths == {0, 1, 2, 6, 7, 8, 13, 14, 15, 20, 21, 22, 27, 28, 29, 34, 35, 36, 41, 42, 43, 48, 49, 50, 55, 56, 57, 62, 63, 64}
Edges == UNION {{V!EdgeVal(j, d) : d \in {x \in -1..1 : V!EdgeOK(j, x)}} : j \in Widths}

VARIABLES ans, snd, id, pat, spn
vars == <<ans, snd, id, pat, spn>>

Init == ans \in BOOLEAN /\ snd \in BOOLEAN /\ id \in Ids /\ pat \in Patterns /\ spn \in Edges
Spec == Init /\ [][UNCHANGED vars]_vars

\* the message of a state (a request carries no switch number)
Msg == [ans |-> ans, snd |-> snd, id |-> id, spn |-> IF ans THEN spn ELSE U!Zero,
        half |-> Fill(pat, IF ans THEN ANSHALF ELSE REQHALF)]

Cut(b) == {SubSeq(b, 1, k) : k \in 0..(Len(b) - 1)}
Extras(b) == {b \o <<x>> : x \in {0, 1, 128, 255}}
Kinds(b) == {<<k>> \o SubSeq(b, 2, Len(b)) : k \in {0, 1, 6, 255}}
\* the body with the kind of another half
Flips(b) == {<<k>> \o SubSeq(b, 2, Len(b)) : k \in 2..5}

RoundTrip ==
    LET e == RkEncode(Msg)
    IN IF ans /\ ~U!Lt(spn, V!Limit) THEN e.err = "overflow"
       ELSE /\ e.err = "ok"
            /\ Len(e.bytes) = (IF ans THEN 9 + V!EncodedLen(spn) + ANSHALF ELSE 9 + REQHALF)
            /\ RkDecode(e.bytes) = [err |-> "ok", ans |-> ans, snd |-> snd, id |-> id, spn |-> Msg.spn,
                                   half |-> Msg.half]

Unique ==
    LET e == RkEncode(Msg)
        cands == IF e.err = "ok" THEN Cut(e.bytes) \cup Extras(e.bytes) \cup Kinds(e.bytes) \cup Flips(e.bytes) ELSE {}
    IN \A b \in cands :
         LET d == RkDecode(b)
         IN d.err = "ok" => RkEncode([ans |-> d.ans, snd |-> d.snd, id |-> d.id, spn |-> d.spn, half |-> d.half])
                              = [err |-> "ok", bytes |-> b]

Strict ==
    LET e == RkEncode(Msg)
    IN e.err = "ok" =>
        /\ \A b \in Cut(e.bytes) : RkDecode(b).err \in {"short", "varint"}
        /\ \A b \in Extras(e.bytes) : RkDecode(b).err = "trailing"
        /\ \A b \in Kinds(e.bytes) : RkDecode(b).err = "kind"
        \* the four kinds are 2, 3 (a request) and 4, 5 (an answer): one of the other message is refused
        /\ \A b \in Flips(e.bytes) : (b[1] >= 4) # ans => RkDecode(b).err # "ok"
=============================================================================
