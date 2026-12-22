---- MODULE SfEvBad ----
\* open: Live_qed Never_11
\* SfEv with no fairness of Up in Spec: `<1>3`, which assumes it, does not
\* give the QED SF1's premise (manyan finds Live violated). Never is false too.
EXTENDS TLAPS
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == x # 1 /\ x' = 1 /\ y' = y
Down == x' = 0 /\ y' = y
A == x = 1 /\ y = 0 /\ y' = 1 /\ x' = x
Next == Up \/ Down \/ A
Spec == Init /\ [][Next]_vars /\ SF_vars(A)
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
THEOREM Never == [](y = 0) /\ [][Next]_vars => <>(y = 1)
<1>1. y = 0 => y = 1
  OBVIOUS
<1> QED
  BY <1>1
====
