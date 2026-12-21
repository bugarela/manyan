\* covers: R43
---- MODULE R43_no_tag ----
EXTENDS Variants
\* @type: (A(Int) | B(Str)) => Bool;
P(v) == VariantGetUnsafe("C", v)
====
