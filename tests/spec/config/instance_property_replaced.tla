\* I!Live is what the configuration puts for N's Live.
---- MODULE instance_property_replaced ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE N
Live2 == <>(x = 7)
Spec == I!Spec
P == I!Live
====
SPECIFICATION Spec
CONSTANT Live <- [N] Live2
PROPERTY P
