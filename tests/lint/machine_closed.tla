\* options: -strict
---- MODULE machine_closed ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES x, pc
vars == <<x, pc>>
Init == x = 0 /\ pc = [p \in Proc |-> 0]
Step(p) == pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1] /\ x' = x
Done(p) == pc[p] = 1 /\ pc' = [pc EXCEPT ![p] = 2] /\ x' = x
P(p) == Step(p) \/ Done(p)
Tick == x < 3 /\ x' = x + 1 /\ UNCHANGED pc
Stop == x = 3 /\ UNCHANGED vars
Next == \/ Tick
        \/ Stop
        \/ \E p \in Proc : P(p)
Safety == Init /\ [][Next]_vars
Fairness == /\ WF_vars(Next)
            /\ WF_vars(Tick)
            /\ WF_x(Tick /\ x < 2)
            /\ SF_vars(Tick \/ Stop)
            /\ \A p \in Proc : WF_vars(P(p)) /\ SF_vars(Done(p))
            /\ WF_vars(\E p \in Proc : Step(p))
            /\ WF_vars(pc # <<>> /\ \E p \in Proc : P(p))
Spec == Safety /\ Fairness
Inline == /\ Init
          /\ [][\/ x' = x + 1 /\ pc' = pc
                \/ UNCHANGED vars]_vars
          /\ WF_vars(x' = x + 1 /\ pc' = pc)
\* a property is no specification
Live == <>(x = 3) /\ WF_vars(x' = 0)
====
