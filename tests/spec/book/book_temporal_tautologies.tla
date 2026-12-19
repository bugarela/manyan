---- MODULE book_temporal_tautologies ----
\* options: -strict
\* book: §8.2 p.92-95, §8.4 p.98, §8.6 p.106, §16.2.4 p.314 — expected
\* No error: each property is a temporal tautology (or, T23, valid for
\* these A and C), checked over every behavior of an unconstrained Next.
\* semantics: TLC "cannot handle" <=> of temporal formulas (T2...T22),
\* though §14.2.4 p.236 lists ≡ among the simple Boolean operators.
EXTENDS Naturals
VARIABLES x, y
v == <<x, y>>
Init == x \in 0..1 /\ y \in 0..1
Next == x' \in 0..1 /\ y' \in 0..1
Spec == Init /\ [][Next]_v
F == x = 1
G == y = 1
A == y = 1 /\ x' = 1 - x /\ y' = y
B == y' # y
C == y = 0 /\ x' = 1 - x /\ y' = y
T1 == []F => F
T2 == (~[]F) <=> <>~F
T3 == [](F /\ G) <=> ([]F /\ []G)
T4 == <>(F \/ G) <=> (<>F \/ <>G)
T5 == ([]F \/ []G) => [](F \/ G)
T6 == <>(F /\ G) => (<>F /\ <>G)
T7 == []<>(F \/ G) <=> ([]<>F \/ []<>G)
T8 == <>[](F /\ G) <=> (<>[]F /\ <>[]G)
T9 == []<><<A \/ B>>_v <=> ([]<><<A>>_v \/ []<><<B>>_v)
T11 == (F ~> G) <=> [](F => <>G)
T12 == WF_v(A) <=> ([]<>~ENABLED <<A>>_v \/ []<><<A>>_v)
T13 == WF_v(A) <=> (<>[]ENABLED <<A>>_v => []<><<A>>_v)
T15 == SF_v(A) <=> (<>[]~ENABLED <<A>>_v \/ []<><<A>>_v)
T16 == SF_v(A) <=> ([]<>ENABLED <<A>>_v => []<><<A>>_v)
T17 == SF_v(A) => WF_v(A)
T20 == <>[]<>F <=> []<>F
T21 == []<>[]F <=> <>[]F
T22 == (WF_v(A) <=> SF_v(A)) <=> ([]<>(~ENABLED <<A>>_v) => <>[](~ENABLED <<A>>_v) \/ []<><<A>>_v)
T23 == WF_v(A \/ C) => (WF_v(A) /\ WF_v(C))
====
SPECIFICATION Spec
PROPERTIES T1 T2 T3 T4 T5 T6 T7 T8 T9 T11 T12 T13 T15 T16 T17 T20 T21 T22 T23
