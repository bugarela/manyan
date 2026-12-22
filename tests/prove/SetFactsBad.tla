---- MODULE SetFactsBad ----
\* open: CantorIn CantorNe NotAll Types Pairs Union Meet Image
\* A false claim of each shape in SetFacts stays open.
EXTENDS Naturals, TLAPS
CONSTANTS P, V
VARIABLES st, msg, f

Init == /\ st = [p \in P |-> "idle"]
        /\ msg = {}
        /\ f = [p \in P |-> [v |-> V, seen |-> {}]]
TypeOK == /\ st \in [P -> {"idle", "busy"}]
          /\ msg \subseteq (P \X {V})
          /\ f \in [P -> [v : {V}, seen : SUBSET P]]
WrongType == /\ st \in [P -> {"busy"}]

THEOREM CantorIn == \A S : \A g \in [S -> SUBSET S] : {x \in S : x \notin g[x]} \in S
  OBVIOUS

THEOREM CantorNe == \A S : \A g \in [S -> SUBSET S] : \A x \in S : g[x] = {z \in S : z \notin g[z]}
  OBVIOUS

THEOREM NotAll == \A S : {z \in S : z \notin z} \in S
  OBVIOUS

THEOREM Types == Init => WrongType
  BY DEF Init, WrongType

THEOREM Pairs == \A a \in P : \A b \in P : <<a, b>>[2] = a
  OBVIOUS

THEOREM Union == \A x \in P : x \in UNION {}
  OBVIOUS

THEOREM Meet == \A x \in P : x \in P \ P
  OBVIOUS

THEOREM Image == \A x \in P : <<x, x>> \in {<<y>> : y \in P}
  OBVIOUS
====
