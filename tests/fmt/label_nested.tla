---- MODULE label_nested ----
A == l :: m :: 1
B == l :: (m :: 2)
C == \A x \in {1} : l(x) :: m :: n :: x = 1
====
