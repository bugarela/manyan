\* covers: R55
---- MODULE R55_let_uses ----
P(x) == LET F(y) == [f |-> x, g |-> y] IN F(1).g = 1 /\ F("a").g = "a"
====
