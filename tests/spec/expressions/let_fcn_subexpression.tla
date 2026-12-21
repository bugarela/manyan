---- MODULE let_fcn_subexpression ----
\* A name through a LET's function f[n \in S] == e is of [n \in S |-> e], as SANY.
EXTENDS Integers, TLC
D(k) == LET f[n \in 1..k] == n * k
            g[n \in 0..k] == IF n = 0 THEN k ELSE g[n - 1] + 1
        IN f[1] + g[k]
Two(k) == LET a == k + 1
              h[n \in {a, k}] == n + a
          IN h[a]
ASSUME PrintT(<<D(3)!:!f, D(3)!:!f!1, D(3)!:!f!(2), D(3)!:!g, D(3)!:!g!1>>)
ASSUME PrintT(<<Two(3)!:!h, Two(3)!:!h!1, Two(3)!:!h!(4)>>)
====
