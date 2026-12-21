\* covers: R56
---- MODULE R56_let_variables_wrong ----
\* @type: a => Bool;
P(x) == LET \* @type: (a, a) => Bool;
            F(y, z) == y = z IN F(1, "a")
====
