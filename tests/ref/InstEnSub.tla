---- MODULE InstEnSub ----
EXTENDS Naturals
VARIABLE y
INSTANCE InstEnN WITH x <- y
Inv == y <= 3
====
