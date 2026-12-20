------------------------------ MODULE MCBFSChecks ------------------------------
(* Every state graph on three states from state 1, or 1 and 2, with state
   3 bad or none; state 2 outside the constraints or not, the step from 1
   to 3 outside the action constraints or not, the steps from 2 violating
   an action property or not, state 2 violating a PROPERTY or not; each
   state its own fingerprint, or 2 and 3 one class of a view. *)
EXTENDS BFS
N == 1..3
AllGraphs == [succ : [N -> SUBSET N], init : {{1}, {1, 2}}, bad : {{}, {3}}, deadlock : BOOLEAN,
              out : {{}, {2}}, cut : {{}, {<<1, 3>>}}, wrong : {{}, {<<2, m>> : m \in N}},
              badInit : {{}, {2}}, fp : {[n \in N |-> n], [n \in N |-> IF n = 1 THEN 1 ELSE 2]}]
================================================================================
CONSTANT Graphs <- AllGraphs
SPECIFICATION Spec
INVARIANT Complete Shortest Levels Kept
PROPERTY Terminates
CHECK_DEADLOCK FALSE
