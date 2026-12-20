---- MODULE one_item_list_left ----
VARIABLES x, y
A == (/\ x) => y
B == (/\ x) /\ y
C == (\/ x) \/ y
D == (/\ x) \/ y
E == (/\ x) <=> y
F == y => (/\ x)
G == (/\ x)'
====
