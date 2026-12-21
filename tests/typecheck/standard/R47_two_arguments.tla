\* covers: R47
---- MODULE R47_two_arguments ----
\* @type: (<<Int, Str>> -> Bool) => Bool;
P(f) == f[1, "a"] = f[<<1, "a">>]
====
