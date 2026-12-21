\* covers: R17
---- MODULE R17_let_not_a_type ----
P ==
  LET \* @type: Foo;
      a == 1
  IN a
====
