--------------------------------- MODULE MCBFS ---------------------------------
(* Every state graph on three states, with every initial and bad set,
   checking deadlock or not. *)
EXTENDS BFS
N == 1..3
AllGraphs == [succ : [N -> SUBSET N], init : (SUBSET N) \ {{}}, bad : SUBSET N, deadlock : BOOLEAN]
================================================================================
CONSTANT Graphs <- AllGraphs
SPECIFICATION Spec
INVARIANT Complete Shortest Levels
PROPERTY Terminates
CHECK_DEADLOCK FALSE
