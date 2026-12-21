\* covers: R47
---- MODULE R47_two_arguments_wrong ----
\* @type: (<<Int, Str>> -> Bool) => Bool;
P(f) == f["a", 1]
====
