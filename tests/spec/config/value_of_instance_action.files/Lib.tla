---- MODULE Lib ----
EXTENDS Naturals
VARIABLE y
Inc == y < 3 /\ y' = y + 1
Crash == y' = 99
====
