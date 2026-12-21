---- MODULE lazy_let_instance ----
\* A function of an instance whose constant stands for a variable is of each state.
EXTENDS Integers
VARIABLES x, y
I == INSTANCE Inner WITH c <- x
Init == LET g == I!G IN x \in {1, 2} /\ y = g[3]
Next == x < 5 /\ x' = x + 1 /\ y' = y + 1
Inv == y = x + 3
Prop == [][LET g == I!G IN g[1]' = g[1] + 1]_x
====
INIT Init
NEXT Next
INVARIANT Inv
PROPERTY Prop
CHECK_DEADLOCK FALSE
