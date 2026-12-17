---- MODULE EnabledAny ----
\* book: §16.2.3 p.312-313 "s[[ENABLED A]] == \E state t : <<s, t>>[[A]]":
\* t is any state, not one of a universe the behaviors stay in. With U,
\* expected as without: E1 and E7 hold, and Spec (whose WF_x(x' = 5) no
\* step meets, ENABLED <<x' = 5>>_x being TRUE) has no behavior, so P holds.
EXTENDS Naturals
VARIABLE x
U == [x : 0..1]
Spec == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 5)
E1 == ENABLED (x' = 5)
E7 == ENABLED (x' = 7 /\ x' # 0)
P == [](x = 0)
====
