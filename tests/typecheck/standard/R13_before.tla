\* covers: R13
---- MODULE R13_before ----
\* @type: Int;
P == 1
\* @type: Int -> Int;
f[x \in {1}] == x
\* @type: Int => Int;
LOCAL F(x) == x
====
