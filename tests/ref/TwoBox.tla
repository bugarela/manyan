---- MODULE TwoBox ----
\* book: §8.2 p.95 "[A /\ B]_v ≡ [A]_v /\ [B]_v" and □ distributes over /\,
\* so Spec equals x = 0 /\ [][x' = (x + 1) % 3 /\ x' # 2]_x, whose state
\* x = 1 has no next state (§14.1: deadlock, ~ENABLED Next) —
\* expected deadlock 2, as for the one-conjunct form (or unknown), not none.
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x /\ [][x' # 2]_x
Inv == x < 2
====
