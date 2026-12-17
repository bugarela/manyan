---- MODULE ss_module_values ----
\* book: §17.5.1 p.328 — expected: EXTENDS Naturals, A, B is legal: + and Two reach M by chains of EXTENDS
EXTENDS Naturals, A, B, L, Sequences
VARIABLE x
\* book: §17.5.3/§11.1.1 p.171 — expected: A's LOCAL Hid is not obtained, so M may define its own
Hid == 100
\* book: §11.1.1 p.171 — expected: Sequences takes Naturals by LOCAL INSTANCE; an extender may redefine an operator
a ++ b == <<a, b>>
\* book: §17.5.5 p.331 — expected: INSTANCE N is legal though N and M both get Bar, from L, which has no declarations
INSTANCE N WITH c <- 1, u <- x
\* book: §17.5.5 p.330 / §10 p.191 — expected: I(p) == INSTANCE ..., I(c1)!Op(d1) substitutes p and the definition's parameter
J(p) == INSTANCE N WITH c <- p, u <- x
\* book: §17.5.5 p.330 — expected: implicit WITH q <- q picks up M's own definition of q
c == 7
K == INSTANCE N WITH u <- 0
\* book: §17.5.6 p.332 — expected: THEOREM Op == e and ASSUME Op == e define Op
THEOREM T == 1 + 1 = 2
ASSUME As == 2 > 1
\* book: §17.5.4 p.329 / §11 — expected: recursive function definitions, global and in LET
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
Init == x = 0
Next == x' = IF x = 0 THEN J(2)!D(3) ELSE x
Inv == /\ Two + 1 = 3
       /\ Pub + Hid = 106
       /\ Len(<<7>>) ++ 2 = <<1, 2>>
       /\ Foo + Bar = 85
       /\ K!Foo = 49
       /\ x \in {0, 23}
       /\ T /\ As
       /\ fact[5] = 120
       /\ (LET g[n \in 0..5] == IF n = 0 THEN 0 ELSE n + g[n - 1] IN g[5]) = 15
====
INIT Init
NEXT Next
INVARIANT Inv
