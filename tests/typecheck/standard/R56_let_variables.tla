\* covers: R56
---- MODULE R56_let_variables ----
\* @type: a => Bool;
P(x) == LET \* @type: a => a;
            F(y) == y IN F(1) = 1 /\ F(x) = x
====
