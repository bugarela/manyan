---- MODULE strict_big_constant ----
\* semantics: the configuration's numeral past 64 bits is an integer, as
\* a module's is with -strict, here 2^70; TLC reads it as a Java int and
\* stops (Specular D-5).
\* options: -strict
EXTENDS Integers, TLC
CONSTANT K
ASSUME PrintT(K = 2^70)
ASSUME PrintT({K, -K})
====
CONSTANT K = 1180591620717411303424
