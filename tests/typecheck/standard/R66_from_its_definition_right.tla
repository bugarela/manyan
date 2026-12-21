\* covers: R66
---- MODULE R66_from_its_definition_right ----
EXTENDS Randomization, TLCExt
P == RandomSubset(1, {1, 2}) = {1} /\ AssertEq(1, 1)
====
