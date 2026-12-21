\* covers: R14
---- MODULE R14_each_name ----
CONSTANTS
  \* @type: Int;
  M,
  \* @type: Str;
  N
VARIABLES
  \* @type: Set(Int);
  x,
  \* @type: Set(Str);
  y
P == M \in x /\ N \in y
====
