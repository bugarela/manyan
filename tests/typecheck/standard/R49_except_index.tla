\* covers: R49
---- MODULE R49_except_index ----
\* @type: (Str -> { f: Int }) => (Str -> { f: Int });
P(x) == [x EXCEPT ![1].f = 2]
====
