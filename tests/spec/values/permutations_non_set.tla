---- MODULE permutations_non_set ----
\* make fuzz-grid: TLC's own error for Permutations of other than a
\* finite set, not the Java override's.
EXTENDS Integers, TLC
ASSUME PrintT(Permutations(<<1>>))
====
