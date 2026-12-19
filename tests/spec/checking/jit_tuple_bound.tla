---- MODULE jit_tuple_bound ----
\* options: -strict
\* CHOOSE and a filter over a tuple of names leave out an element that is
\* not such a tuple, compiled (-jit) too: the invariant is violated.
\* semantics: CHOOSE and a filter range over the pairs of v (Specifying
\* Systems 16.1.6), as tests/spec/values/tuple_binders_left_out; TLC fails
\* on the CHOOSE instead (docs/manual.md, "A tuple of names").
EXTENDS Naturals
VARIABLES v, n
Init == v = {<<1>>, <<5, 6>>} /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ v' = v
Inv == n < 2 \/ ((CHOOSE <<x, y>> \in v : n >= 0) = <<1>> /\ {<<x, y>> \in v : n >= 0} = v)
====
INIT Init
NEXT Next
INVARIANT Inv
