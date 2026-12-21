\* covers: R60
\* semantics: Apalache gives a variable in a LET another type than around it
---- MODULE R60_variable_in_let ----
VARIABLE
  \* @type: Set(a);
  x
P == LET G == x = {1} IN G /\ x = {"a"}
====
