\* covers: R53
---- MODULE R53_forms ----
\* @type: () => Int;
A == 1
\* @type: Int;
B == 1
\* @type: Int -> Int;
f[x \in {1}] == x
\* @type: () => Int -> Int;
g[x \in {1}] == x
====
