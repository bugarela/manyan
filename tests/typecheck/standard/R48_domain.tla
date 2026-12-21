\* covers: R48
---- MODULE R48_domain ----
\* @type: (Str -> a, Seq(b), <<c, d>>, { f: e }) => Bool;
P(f, s, t, r) == DOMAIN f = {"a"} /\ DOMAIN s = {1} /\ DOMAIN t = {1, 2} /\ DOMAIN r = {"f"}
====
