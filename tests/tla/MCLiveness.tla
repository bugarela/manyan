------------------------------ MODULE MCLiveness -------------------------------
(* Every product graph on three nodes from node 1, with no eventuality,
   one of a state fulfilled at node 3, or that and one of an action
   fulfilled at node 1; under no fairness condition, one with its
   steps the edges into some nodes, or two without steps. *)
EXTENDS Liveness
N == 1..3
Into(T) == {e \in N \X N : e[2] \in T}
One == [strong : BOOLEAN, enabled : SUBSET N, step : {Into(T) : T \in SUBSET N}]
Bare == [strong : BOOLEAN, enabled : SUBSET N, step : {{}}]
AllGraphs == [succ : [N -> SUBSET N], init : {{1}},
              evs : {{}, {[nodes |-> {3}, action |-> FALSE]},
                     {[nodes |-> {3}, action |-> FALSE], [nodes |-> {1}, action |-> TRUE]}},
              fairs : {<<>>} \cup {<<f>> : f \in One} \cup {<<f, h>> : f, h \in Bare}]
================================================================================
CONSTANT Graphs <- AllGraphs
SPECIFICATION Spec
INVARIANT Complete PemSound LassoFair
