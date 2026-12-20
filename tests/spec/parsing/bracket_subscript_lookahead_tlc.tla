---- MODULE bracket_subscript_lookahead_tlc ----
\* As TLC without -strict: after [, SANY's lookahead for a bound tuple
\* does not count >>_ as a closer, so the >> before \in closes the tuple
\* and it is taken for a bound (sany-004). tuple_subscript_lookahead has
\* TLA+'s reading.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Inv == << [<< ENABLED <<x' = 1 - x>>_x >> EXCEPT ![1] = FALSE] >> \in {<<<<FALSE>>>>}
====
SPECIFICATION Spec
INVARIANT Inv
