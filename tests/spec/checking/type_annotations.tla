\* covers: R69
---- MODULE type_annotations ----
EXTENDS Integers
CONSTANT N
VARIABLES
  \* @type: Str;
  \* @type: Str;
  x,
  y
\* @type: Foo => $missing;
Mixed(a) == IF a = 0 THEN "zero" ELSE a
(* the @type of the next is $missing, @typeAlias: Foo = [a: Int]; *)
Init == x = 0 /\ y = Mixed(0)
\* @type: Int;
Next == x < N /\ x' = x + 1 /\ y' = Mixed(x')
\* @type(1)
Bounded == x < 2
====
CONSTANT N = 3
INIT Init
NEXT Next
INVARIANT Bounded
