\* covers: R45
---- MODULE R45_applied ----
\* @type: (Int -> a, Seq(b), <<c, d>>, { f: e }) => Bool;
P(f, s, t, r) == f[1] = f[2] /\ s[1] = s[2] /\ t[2] = t[2] /\ r["f"] = r.f
====
