---- MODULE SfEv ----
\* open:
\* SF1, its third premise `[]P => <>ENABLED <<A>>_v`: A, enabled only
\* where x = 1, strongly fair, is taken, for Up, weakly fair, makes x 1
\* again and again.
EXTENDS TLAPS
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == x # 1 /\ x' = 1 /\ y' = y
Down == x' = 0 /\ y' = y
A == x = 1 /\ y = 0 /\ y' = 1 /\ x' = x
Next == Up \/ Down \/ A
Spec == Init /\ [][Next]_vars /\ WF_vars(Up) /\ SF_vars(A)
THEOREM Live == Spec => ((y = 0) ~> (y = 1))
<1>1. y = 0 /\ [Next]_vars => (y = 0)' \/ (y = 1)'
  BY DEF Next, Up, Down, A, vars
<1>2. y = 0 /\ <<Next /\ A>>_vars => (y = 1)'
  BY DEF Next, Up, Down, A, vars
<1>3. [](y = 0) /\ [][Next]_vars /\ WF_vars(Up) => <>ENABLED <<A>>_vars
  <2>1. x # 1 /\ y = 0 /\ [Next]_vars => (x # 1 /\ y = 0)' \/ (x = 1 \/ y = 1)'
    BY DEF Next, Up, Down, A, vars
  <2>2. x # 1 /\ y = 0 /\ <<Next /\ Up>>_vars => (x = 1 \/ y = 1)'
    BY DEF Next, Up, Down, A, vars
  <2>3. x # 1 /\ y = 0 => ENABLED <<Up>>_vars
    BY DEF Up, vars
  <2>4. [][Next]_vars /\ WF_vars(Up) => ((x # 1 /\ y = 0) ~> (x = 1 \/ y = 1))
    BY <2>1, <2>2, <2>3
  <2>5. x = 1 /\ y = 0 => x = 1 \/ y = 1
    OBVIOUS
  <2>6. [][Next]_vars /\ WF_vars(Up) => ((x = 1 /\ y = 0) ~> (x = 1 \/ y = 1))
    BY <2>5
  <2>7. [][Next]_vars /\ WF_vars(Up) => (((x # 1 /\ y = 0) \/ (x = 1 /\ y = 0)) ~> (x = 1 \/ y = 1))
    BY <2>4, <2>6
  <2>8. y = 0 => (x # 1 /\ y = 0) \/ (x = 1 /\ y = 0)
    OBVIOUS
  <2>9. [][Next]_vars /\ WF_vars(Up) => ((y = 0) ~> ((x # 1 /\ y = 0) \/ (x = 1 /\ y = 0)))
    BY <2>8
  <2>10. [][Next]_vars /\ WF_vars(Up) => ((y = 0) ~> (x = 1 \/ y = 1))
    BY <2>9, <2>7
  <2>11. y = 0 /\ (x = 1 \/ y = 1) => ENABLED <<A>>_vars
    BY DEF A, vars
  <2> QED
    BY <2>10, <2>11
<1> QED
  BY <1>1, <1>2, <1>3 DEF Spec
THEOREM Again == [](y = 0) /\ [][Next]_vars /\ WF_vars(Up) => <>(y = 0)
<1>1. y = 0 => y = 0
  OBVIOUS
<1> QED
  BY <1>1
THEOREM Bare == [](y = 0) => <>(y = 0)
<1>1. y = 0 => y = 0
  OBVIOUS
<1> QED
  BY <1>1
====
