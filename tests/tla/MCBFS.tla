--------------------------------- MODULE MCBFS ---------------------------------
(* Every state graph on three states, with every initial and bad set,
   checking deadlock or not; no constraint, action property or view. *)
EXTENDS BFS
N == 1..3
AllGraphs == [succ : [N -> SUBSET N], init : (SUBSET N) \ {{}}, bad : SUBSET N, deadlock : BOOLEAN,
              out : {{}}, cut : {{}}, wrong : {{}}, badInit : {{}}, fp : {[n \in N |-> n]}]
================================================================================
CONSTANT Graphs <- AllGraphs
SPECIFICATION Spec
INVARIANT Complete Shortest Levels Kept
PROPERTY Terminates
CHECK_DEADLOCK FALSE
