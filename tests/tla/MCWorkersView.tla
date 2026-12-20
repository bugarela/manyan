------------------------------ MODULE MCWorkersView ----------------------------
(* Levels of three states, in batches of two, expanded by one worker and the
   search, under a view that makes states 2 and 3 one class: each state
   with no successor, one, or both in either order; any of the two bad. *)
EXTENDS Workers
Lists == {<<>>, <<2>>, <<3>>, <<2, 3>>, <<3, 2>>}
AllCases == [succ : [1..3 -> Lists], fp : {[s \in {2, 3} |-> 2]}, known : {{}}, bad : SUBSET {2, 3},
             error : {{}}, deadlock : {FALSE}]
================================================================================
CONSTANT Cases <- AllCases
CONSTANT Workers = {w}
CONSTANT B = 2
SPECIFICATION Spec
INVARIANT Same OneClaim
PROPERTY Ends
CHECK_DEADLOCK FALSE
