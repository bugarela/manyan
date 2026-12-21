\* covers: R49
---- MODULE R49_except ----
EXTENDS Integers
\* @type: (Str -> { f: Int, g: Seq(Int) }) => Bool;
P(x) == x = [x EXCEPT !["a"].f = @ + 1, !["b"].g[1] = 2]
====
