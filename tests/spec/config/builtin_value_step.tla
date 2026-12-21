---- MODULE builtin_value_step ----
\* As builtin_value, in a step; and other built-ins.
EXTENDS Integers, Sequences
VARIABLE x
S == INSTANCE Sequences
ASSUME 2 \notin Int
ASSUME Len(<<4, 5>>) = 1
ASSUME S!Len(<<4, 5>>) = 2
ASSUME <<1>> \notin Seq({1})
Init == x = 0
Next == \E n \in 0..3 : n \in Nat /\ x' = n
====
INIT Init
NEXT Next
CONSTANTS
  Nat = {0, 1}
  Int = {0, 1}
  Len = 1
  Seq = {}
