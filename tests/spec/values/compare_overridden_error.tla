---- MODULE compare_overridden_error ----
\* make fuzz-grid: TLC names Nat, Int, STRING and Seq(S) in an error of
\* order as overridden values.
EXTENDS Integers, TLC
ASSUME PrintT({0, Nat})
====
