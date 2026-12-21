\* covers: R55
---- MODULE R55_let_parameter ----
\* @type: a => Bool;
P(x) == LET F(y) == x = y IN F(1) /\ F("a")
====
