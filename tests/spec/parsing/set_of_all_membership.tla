---- MODULE set_of_all_membership ----
\* options: -strict
\* semantics: {1 \in S : y \in T} is the set of all 1 \in S, which SANY does not allow
\* In {e : y \in T}, e is any expression, even a membership whose left
\* side binds nothing: {1 \in S : y \in T} is {TRUE}. SANY rejects the
\* form unless e is parenthesized.
EXTENDS Naturals, TLC
S == {1, 2}
ASSUME PrintT({1 \in S : y \in 1..3})
ASSUME PrintT({y + 1 \in S : y \in 0..2})
ASSUME PrintT({(1 \in S) : y \in 1..3})
====
