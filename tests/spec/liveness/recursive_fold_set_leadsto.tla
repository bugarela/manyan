---- MODULE recursive_fold_set_leadsto ----
\* (#132) ApaFoldSet of a LET operator that reads a variable, left of ~>:
\* a state predicate.
\* Apalache is its module, in recursive_fold_set_leadsto.files.
EXTENDS Integers, Sequences, Apalache
VARIABLE var0
Init == var0 = TRUE
Next == var0' = ~var0
Spec == Init /\ [][Next]_var0
Inv == var0
Prop == (LET Lambda4(parameter2, parameter3) == var0 IN ApaFoldSet(Lambda4, FALSE, {TRUE, FALSE})) ~> var0
====
SPECIFICATION Spec
PROPERTY Prop
