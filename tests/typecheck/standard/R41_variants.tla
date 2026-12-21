\* covers: R41
---- MODULE R41_variants ----
EXTENDS Variants
\* @type: Set(A(Int) | B(Str));
P == {Variant("A", 1), Variant("B", "a")}
Q == {Variant("A", 1), Variant("B", "a"), Variant("C", TRUE)}
====
