---- MODULE recursive_fold_seq_eventually ----
\* (#132) ApaFoldSeqLeft of a LET operator that reads a variable, under <>:
\* a state predicate, never true.
\* Apalache is its module, in recursive_fold_seq_eventually.files.
EXTENDS Integers, Sequences, Apalache
VARIABLE var0
Init == var0 = FALSE
Next == UNCHANGED var0
Spec == Init /\ [][Next]_var0
Inv == var0
Prop == <>(LET Lambda5(parameter3, parameter4) == var0 IN ApaFoldSeqLeft(Lambda5, FALSE, <<TRUE, FALSE>>))
====
SPECIFICATION Spec
PROPERTY Prop
