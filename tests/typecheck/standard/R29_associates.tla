\* covers: R29
---- MODULE R29_associates ----
\* @type: (Int) => Int -> Int;
F(x) == [y \in {1} |-> x]
\* @type: (Int -> (Int -> Int)) => Bool;
G(f) == \A x \in DOMAIN f : f[x] = F(x)
====
