\* A record written in an ASSUME, in an operator's body or a LET keeps its
\* fields in the order written, for ToString, as TLC; a constant's
\* definition, which TLC computes before, has them in its order (Specular
\* D-27). a is named before b, so that order is not the written one.
---- MODULE record_order_assume ----
EXTENDS TLC, Integers
Z == [a |-> 0, b |-> 0]
Def == [b |-> 1, a |-> 2]
Op(x) == [b |-> x, a |-> 2]
ASSUME ToString([b |-> 1, a |-> 2]) = "[b |-> 1, a |-> 2]"
ASSUME ToString(Op(1)) = "[b |-> 1, a |-> 2]"
ASSUME ToString(LET r == [b |-> 1, a |-> 2] IN {r}) = "{[b |-> 1, a |-> 2]}"
ASSUME ToString(Def) = "[a |-> 2, b |-> 1]"
====
