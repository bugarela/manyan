---- MODULE memo_argument_stack ----
\* An argument that fails only where the body needs it, as in the body of
\* a function constructor: TLC's call stack runs through the constructor.
EXTENDS Integers, Sequences
VARIABLE x
V(tag, val) == [t \in {tag} |-> val]
Get(tag, v, d) == IF tag \in DOMAIN v THEN v[tag] ELSE d
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == Len(Get("A", V("B", CASE x = 5 -> <<1>>), <<1, 2, 3>>)) = 3
====
INIT Init
NEXT Next
INVARIANT Inv
