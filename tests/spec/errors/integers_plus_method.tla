---- MODULE integers_plus_method ----
\* With Integers in the spec, TLC applies Naturals' + by Integers' class,
\* which it loads after Naturals': its error names Integers.Plus.
\* options: -noGenerateSpecTE
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x' = x + {}
====
INIT Init
NEXT Next
