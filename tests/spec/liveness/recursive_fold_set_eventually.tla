---- MODULE recursive_fold_set_eventually ----
\* (#132) ApaFoldSet, RECURSIVE, of a LET operator that reads a variable,
\* under <>: a state predicate, and Inv fails first.
\* Apalache is its module, in recursive_fold_set_eventually.files.
EXTENDS Integers, Sequences, Apalache
VARIABLE var0
Init == var0 = TRUE
Next == var0' = ~var0
Spec == Init /\ [][Next]_var0
Inv == var0
Prop == <>(LET Lambda5(parameter3, parameter4) == parameter3 => var0 IN ApaFoldSet(Lambda5, FALSE, {"1", "2", "3"}))
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
