---- MODULE BookTaut ----
\* book: §8.1-8.6, §16.2.4 — T* are temporal tautologies (hold), N* are not
\* (violated); T10/T14/T18/T19 are forms TLC and Manyan refuse.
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
T1 == []F => F
T2 == (~[]F) <=> <>~F
T3 == [](F /\ G) <=> ([]F /\ []G)
T4 == <>(F \/ G) <=> (<>F \/ <>G)
T5 == ([]F \/ []G) => [](F \/ G)
T6 == <>(F /\ G) => (<>F /\ <>G)
T7 == []<>(F \/ G) <=> ([]<>F \/ []<>G)
T8 == <>[](F /\ G) <=> (<>[]F /\ <>[]G)
T9 == []<><<A \/ B>>_v <=> ([]<><<A>>_v \/ []<><<B>>_v)
T10 == [][A /\ B]_v <=> ([][A]_v /\ [][B]_v)
T11 == (F ~> G) <=> [](F => <>G)
T12 == WF_v(A) <=> ([]<>~ENABLED <<A>>_v \/ []<><<A>>_v)
T13 == WF_v(A) <=> (<>[]ENABLED <<A>>_v => []<><<A>>_v)
T14 == WF_v(A) <=> []([]ENABLED <<A>>_v => <><<A>>_v)
T15 == SF_v(A) <=> (<>[]~ENABLED <<A>>_v \/ []<><<A>>_v)
T16 == SF_v(A) <=> ([]<>ENABLED <<A>>_v => []<><<A>>_v)
T17 == SF_v(A) => WF_v(A)
T18 == <><<A>>_v <=> ~[][~A]_v
T19 == [](F => []F \/ <><<A>>_v) => ([](F => <><<A>>_v) <=> []([]F => <><<A>>_v))
T20 == <>[]<>F <=> []<>F
T21 == []<>[]F <=> <>[]F
T22 == (WF_v(A) <=> SF_v(A)) <=> ([]<>(~ENABLED <<A>>_v) => <>[](~ENABLED <<A>>_v) \/ []<><<A>>_v)
C == y = 0 /\ x' = 1 - x /\ y' = y
N7 == (WF_v(A) /\ WF_v(C)) => WF_v(A \/ C)
T23 == WF_v(A \/ C) => (WF_v(A) /\ WF_v(C))
N9 == []((x = 0) => [](x = 0))
N1 == F => []F
N2 == [](F \/ G) => ([]F \/ []G)
N3 == WF_v(A) => SF_v(A)
N4 == <>F => []<>F
N5 == (F ~> G) => (G ~> F)
N6 == <>(<<A>>_v) => <>[](x = 0)
====
