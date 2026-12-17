---- MODULE book_action_operators ----
\* book: §16.2.3 p.312 "[A]_e == A \/ (e' = e)", "<<A>>_e == A /\ (e' # e)",
\* "UNCHANGED e == e' = e"; §8.2 p.95 "[A /\ B]_v ≡ [A]_v /\ [B]_v",
\* "<<A \/ B>>_v ≡ <<A>>_v \/ <<B>>_v"; §8.1 p.91 ~[~A]_v ≡ <<A>>_v;
\* §16.2.2 ENABLED in a state function, primed — expected No error.
EXTENDS Naturals
CONSTANT K
VARIABLES x, y
v == <<x, y>>
Init == x \in 0..1 /\ y \in 0..1
Next == x' \in 0..1 /\ y' \in 0..1
Spec == Init /\ [][Next]_v
A1 == [][ ([x' = 1 - x]_y) <=> ((x' = 1 - x) \/ y' = y) ]_v
A2 == [][ (<<x' = 1 - x>>_y) <=> ((x' = 1 - x) /\ y' # y) ]_v
A3 == [][ (UNCHANGED v) <=> (x' = x /\ y' = y) ]_v
A4 == [][ (UNCHANGED <<x, <<y>> >>) <=> (UNCHANGED x /\ UNCHANGED y) ]_v
A5 == [][ UNCHANGED (x + y) <=> ((x + y)' = x + y) ]_v
A6 == [][ UNCHANGED K /\ UNCHANGED <<>> /\ [FALSE]_K /\ ~<<TRUE>>_K ]_v
A7 == [][ (ENABLED (y = 1 /\ x' = 1 - x))' <=> (y' = 1) ]_v
A8 == [][ [x' = 1 /\ y' = 1]_v <=> ([x' = 1]_v /\ [y' = 1]_v) ]_v
A9 == [][ <<x' = 1 \/ y' = 1>>_v <=> (<<x' = 1>>_v \/ <<y' = 1>>_v) ]_v
A10 == [][ (~[~(x' = 1)]_x) <=> <<x' = 1>>_x ]_v
====
CONSTANT K = 7
SPECIFICATION Spec
PROPERTIES A1 A2 A3 A4 A5 A6 A7 A8 A9 A10
