---- MODULE assume_levels_each ----
\* Each assumption not of level 0 is an error, as SANY: after the
\* definitions' level errors, with the theorems', in their order.
VARIABLE x
ASSUME x = 1
ASSUME A == x' = 2
THEOREM (x')' = 3
D(p) == {p}
Use == D([](x = 4))
ASSUME B == [](x = 5)
====
