\* covers: R54
---- MODULE R54_one_use ----
F(x, y) == x = y
P == F(1, "a")
====
