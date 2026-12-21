\* covers: R24
---- MODULE R24_variable_right ----
\* @typeAlias: pair = <<a, a>>;
\* @type: (a, $pair) => Bool;
F(x, p) == p = <<x, x>>
P == F(1, <<2, 3>>)
====
