\* covers: R17
---- MODULE R17_let_wrong ----
P ==
  LET \* @type: Str;
      a == 1
  IN a = 1
====
