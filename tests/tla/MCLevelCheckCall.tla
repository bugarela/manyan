------------------------- MODULE MCLevelCheckCall -----------------------------
(* Every body of two operators over p and the leaves, one operand of a
   binary operator a leaf, with arguments of each level. *)
EXTENDS LevelCheckCall
Leaves == {[op |-> o, args |-> <<>>] : o \in {"p", "c0", "v1", "a2"}}
Grow(S) == S \cup {[op |-> o, args |-> <<e>>] : o \in {"prime", "enabled", "set", "always"}, e \in S}
             \cup {[op |-> o, args |-> <<l, r>>] : o \in {"and", "exists"}, <<l, r>> \in (S \X Leaves) \cup (Leaves \X S)}
AllBodies == Grow(Grow(Leaves))
================================================================================
CONSTANT Bodies <- AllBodies
CONSTANT Actuals = {0, 1, 2, 3}
SPECIFICATION Spec
INVARIANT SameLevel SameBounds SameAssume
CHECK_DEADLOCK FALSE
