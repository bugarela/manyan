\* covers: R49
---- MODULE R49_except_value ----
\* @type: (Str -> { f: Int }) => (Str -> { f: Int });
P(x) == [x EXCEPT !["a"].f = "b"]
====
