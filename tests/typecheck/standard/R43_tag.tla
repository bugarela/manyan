\* covers: R43
---- MODULE R43_tag ----
EXTENDS Variants
\* @type: (A(Int) | B(Str)) => Str;
P(v) == VariantGetUnsafe("B", v)
====
