\* covers: R26
---- MODULE R26_order ----
VARIABLES
  \* @type: { a: Int, b: Str };
  x,
  \* @type: { b: Str, a: Int };
  y,
  \* @type: A(Int) | B(Str);
  v,
  \* @type: B(Str) | A(Int);
  w
P == x = y /\ v = w
====
