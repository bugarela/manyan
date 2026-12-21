\* covers: R67
---- MODULE R67_type_in_let ----
VARIABLE x
P == 1 = "a"
Q == LET \* @type: Foo;
         a == 1 IN a
====
