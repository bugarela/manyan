\* covers: R42
---- MODULE R42_literal ----
EXTENDS Variants
\* @type: (A(Int) | B(Str)) => Int;
P(v) == VariantGetOrElse("A", v, 1)
====
