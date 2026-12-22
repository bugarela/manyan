---- MODULE level_nested_lets ----
\* Forty LETs nested in an operator, each using the one inside twice and
\* the operator's parameter: each LET definition's level is found once
\* for the parameter, where it was found again at each use, 2^40 times
\* (tla-py's translated models never ended).
EXTENDS Integers
VARIABLE x
Op(p) == LET a39 == LET a38 == LET a37 == LET a36 == LET a35 == LET a34 == LET a33 == LET a32 == LET a31 == LET a30 == LET a29 == LET a28 == LET a27 == LET a26 == LET a25 == LET a24 == LET a23 == LET a22 == LET a21 == LET a20 == LET a19 == LET a18 == LET a17 == LET a16 == LET a15 == LET a14 == LET a13 == LET a12 == LET a11 == LET a10 == LET a9 == LET a8 == LET a7 == LET a6 == LET a5 == LET a4 == LET a3 == LET a2 == LET a1 == LET a0 == p + 1 IN a0 + a0 + 1 IN a1 + a1 + 1 IN a2 + a2 + 1 IN a3 + a3 + 1 IN a4 + a4 + 1 IN a5 + a5 + 1 IN a6 + a6 + 1 IN a7 + a7 + 1 IN a8 + a8 + 1 IN a9 + a9 + 1 IN a10 + a10 + 1 IN a11 + a11 + 1 IN a12 + a12 + 1 IN a13 + a13 + 1 IN a14 + a14 + 1 IN a15 + a15 + 1 IN a16 + a16 + 1 IN a17 + a17 + 1 IN a18 + a18 + 1 IN a19 + a19 + 1 IN a20 + a20 + 1 IN a21 + a21 + 1 IN a22 + a22 + 1 IN a23 + a23 + 1 IN a24 + a24 + 1 IN a25 + a25 + 1 IN a26 + a26 + 1 IN a27 + a27 + 1 IN a28 + a28 + 1 IN a29 + a29 + 1 IN a30 + a30 + 1 IN a31 + a31 + 1 IN a32 + a32 + 1 IN a33 + a33 + 1 IN a34 + a34 + 1 IN a35 + a35 + 1 IN a36 + a36 + 1 IN a37 + a37 + 1 IN a38 + a38 + 1 IN a39 + a39
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x >= 0 \/ Op(x) > 0
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
