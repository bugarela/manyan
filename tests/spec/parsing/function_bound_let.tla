---- MODULE function_bound_let ----
\* options: -strict
\* semantics: f[x \in LET ... IN S] == e defines f, which SANY rejects at the LET's ==
\* A function definition's bound is any expression, a LET too; SANY takes
\* the first == it meets for the definition's.
EXTENDS Naturals, TLC
F[x \in LET y == 1 IN {y, y + 1}] == x + 1
G == LET H[x \in {LET z == 2 IN z}] == x * 3 IN H[2]
ASSUME PrintT(<<F, G>>)
====
