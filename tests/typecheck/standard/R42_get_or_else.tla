\* covers: R42
\* semantics: Apalache ends in an exception where VariantGetOrElse's tag is not a string literal
---- MODULE R42_get_or_else ----
EXTENDS Variants
P(t, v) == VariantGetOrElse(t, v, 1)
====
