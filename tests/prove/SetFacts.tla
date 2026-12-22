---- MODULE SetFacts ----
\* open:
\* What `tla` knows of sets: comprehensions, SUBSET, UNION, \X, tuples.
EXTENDS Naturals, TLAPS
CONSTANTS P, V
VARIABLES st, msg, f

Init == /\ st = [p \in P |-> "idle"]
        /\ msg = {}
        /\ f = [p \in P |-> [v |-> V, seen |-> {}]]
TypeOK == /\ st \in [P -> {"idle", "busy"}]
          /\ msg \subseteq (P \X {V})
          /\ f \in [P -> [v : {V}, seen : SUBSET P]]

THEOREM CantorIn == \A S : \A g \in [S -> SUBSET S] : {x \in S : x \notin g[x]} \in SUBSET S
  OBVIOUS

THEOREM CantorNe == \A S : \A g \in [S -> SUBSET S] : \A x \in S : g[x] # {z \in S : z \notin g[z]}
  OBVIOUS

THEOREM NotAll == \A S : {z \in S : z \notin z} \notin S
  OBVIOUS

THEOREM Types == Init => TypeOK
  BY DEF Init, TypeOK

THEOREM Pairs == \A a \in P : \A b \in P : <<a, b>> \in P \X P /\ <<a, b>>[1] = a /\ <<a, b>>[2] = b
  OBVIOUS

THEOREM Union == \A x \in P : x \in UNION {P}
  OBVIOUS

THEOREM Meet == \A x \in P : x \in P \cap P /\ x \notin P \ P
  OBVIOUS

THEOREM Image == \A x \in P : <<x>> \in {<<y>> : y \in P}
  OBVIOUS
====
