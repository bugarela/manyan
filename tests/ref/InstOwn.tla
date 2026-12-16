---- MODULE InstOwn ----
EXTENDS Naturals
VARIABLE x
Foo == 7
INSTANCE InstOwnN
Init == x = 0
Next == x' = x
B2 == Bar = 2
B7 == Bar = 7
F7 == Foo = 7
====
