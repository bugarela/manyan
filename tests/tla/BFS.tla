---------------------------------- MODULE BFS ----------------------------------
(* The safety search of Manyan (manyan.c, search, init_emit, check_initial
   and search_emit; docs/standards/tla2.md, 10.4) on an explicit state
   graph. The initial states are emitted in any order: each is checked,
   its invariants then its state-predicate PROPERTYs (implied_inits), when
   it is outside the state constraints, which keep it out of the model, or
   when it is new; one whose fingerprint is seen already is dropped
   unchecked. Then states are expanded level by level, in any order within
   a level, each the state kept for its fingerprint, its successors in any
   order. A successor whose fingerprint is seen has its step checked
   against the action properties; one outside the constraints or the
   action constraints is not kept, but its invariants are checked, then
   its step; a new one is kept and checked so. The first error stops the
   search, as does, when deadlock is checked, a state with no successor
   at all. It reports the counts Manyan prints: states generated (with
   duplicates and states outside the model), distinct states and the
   depth, or the length of the trace to the error.

   The fingerprint is the state's, or under a VIEW or SYMMETRY its class's
   (fp): the state kept for a class is the first found, and the search
   goes on from it. A successor outside the model whose class is seen is
   taken as seen or as outside, as search_emit has its fingerprint before
   the constraints or not.

   Not here: -continue, which goes on after an error; -dfid, TLC's
   iterative deepening (dfid), a search of its own; and -coordinator,
   whose protocol is another than the workers' (Workers). *)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANT Graphs   \* a set of [succ, init, bad, deadlock, out, cut, wrong, badInit, fp]:
                  \* succ[n] are n's successors; out the states outside the state
                  \* constraints, cut the steps outside the action constraints, wrong
                  \* the steps violating an action property, badInit the initial
                  \* states violating a PROPERTY, fp[n] n's fingerprint

VARIABLES g, todo, seen, rep, cur, nxt, level, generated, result, trace
vars == <<g, todo, seen, rep, cur, nxt, level, generated, result, trace>>

Init == /\ g \in Graphs
        /\ todo = g.init
        /\ seen = [f \in {} |-> 0] /\ rep = [f \in {} |-> 0]
        /\ cur = {} /\ nxt = {}
        /\ level = 1 /\ generated = 0
        /\ result = "running" /\ trace = 0

Add(f, s, l) == [x \in DOMAIN s \cup {f} |-> IF x = f THEN l ELSE s[x]]

(* init_emit and check_initial. *)
Emit(n) ==
    LET f == g.fp[n]
        new == n \notin g.out /\ f \notin DOMAIN seen
        checked == n \in g.out \/ new
    IN /\ todo' = todo \ {n}
       /\ generated' = generated + 1
       /\ seen' = IF new THEN Add(f, seen, 1) ELSE seen
       /\ rep' = IF new THEN Add(f, rep, n) ELSE rep
       /\ cur' = IF new THEN cur \cup {f} ELSE cur
       /\ CASE checked /\ n \in g.bad     -> result' = "invariant" /\ trace' = 1
            [] checked /\ n \in g.badInit -> result' = "property" /\ trace' = 1
            [] OTHER                      -> UNCHANGED <<result, trace>>
       /\ UNCHANGED <<g, nxt, level>>

(* search_emit on the successor m of n, from a: the results it may have. *)
EmitStep(a, n, m) ==
    LET f == g.fp[m]
        e == <<n, m>>
        outside == m \in g.out \/ e \in g.cut
        Check(b) == CASE m \in g.bad  -> {[b EXCEPT !.result = "invariant"]}
                      [] e \in g.wrong -> {[b EXCEPT !.result = "action"]}
                      [] OTHER        -> {b}
        Seen == IF e \in g.wrong THEN {[a EXCEPT !.result = "action"]} ELSE {a}
    IN IF a.result # "running" THEN {a}
       ELSE IF f \in DOMAIN a.seen THEN Seen \cup (IF outside THEN Check(a) ELSE {})
       ELSE IF outside THEN Check(a)
       ELSE Check([a EXCEPT !.seen = Add(f, @, level + 1), !.rep = Add(f, @, m), !.nxt = @ \cup {f}])

RECURSIVE EmitAll(_, _, _, _)
EmitAll(A, n, order, i) ==
    IF i > Len(order) THEN A
    ELSE EmitAll(UNION {EmitStep(a, n, order[i]) : a \in A}, n, order, i + 1)

Orders(S) == {o \in [1..Cardinality(S) -> S] : \A i, j \in DOMAIN o : o[i] = o[j] => i = j}

Expand(f) ==
    LET n == rep[f]
        start == [seen |-> seen, rep |-> rep, nxt |-> nxt, result |-> result]
    IN /\ todo = {}
       /\ cur' = cur \ {f}
       /\ generated' = generated + Cardinality(g.succ[n])
       /\ IF g.succ[n] = {} /\ g.deadlock
          THEN result' = "deadlock" /\ trace' = level /\ UNCHANGED <<seen, rep, nxt>>
          ELSE \E o \in Orders(g.succ[n]) : \E a \in EmitAll({start}, n, o, 1) :
                   /\ seen' = a.seen /\ rep' = a.rep /\ nxt' = a.nxt /\ result' = a.result
                   /\ trace' = IF a.result = "running" THEN trace ELSE level + 1
       /\ UNCHANGED <<g, todo, level>>

Advance == /\ todo = {} /\ cur = {} /\ nxt # {}
           /\ cur' = nxt /\ nxt' = {} /\ level' = level + 1
           /\ UNCHANGED <<g, todo, seen, rep, generated, result, trace>>

Finish == /\ todo = {} /\ cur = {} /\ nxt = {}
          /\ result' = "ok"
          /\ UNCHANGED <<g, todo, seen, rep, cur, nxt, level, generated, trace>>

Next == IF result = "running"
        THEN (\E n \in todo : Emit(n)) \/ (\E f \in cur : Expand(f)) \/ Advance \/ Finish
        ELSE UNCHANGED vars

-------------------------------------------------------------------------------
(* What the search must find, stated without it, where each state is its
   own fingerprint. Kept states are reachable from the initial ones in the
   model by steps in the model; Within[k] holds those within k steps, and
   Dist(n) is n's level. Each kept state's successors are checked, the
   initial states all. *)
Nodes == DOMAIN g.succ
In(n, m) == m \notin g.out /\ <<n, m>> \notin g.cut
Within[k \in 0..Cardinality(Nodes)] ==
    IF k = 0 THEN g.init \ g.out
    ELSE Within[k - 1] \cup UNION {{m \in g.succ[n] : In(n, m)} : n \in Within[k - 1]}
Reach == Within[Cardinality(Nodes)]
Dist(n) == 1 + CHOOSE k \in 0..Cardinality(Nodes) : n \in Within[k] /\ (k = 0 \/ n \notin Within[k - 1])
Sum(f, S) == LET s[T \in SUBSET S] == IF T = {} THEN 0 ELSE LET x == CHOOSE x \in T : TRUE IN f[x] + s[T \ {x}]
             IN s[S]

(* The level at which each error is found: an initial state's at 1, a
   deadlock at its state's level, a successor's at its parent's plus one. *)
InitErrors == {<<1, "invariant">> : n \in g.init \cap g.bad}
              \cup {<<1, "property">> : n \in g.init \cap g.badInit}
StepErrors == {<<Dist(n) + 1, "invariant">> : n \in {n \in Reach : \E m \in g.succ[n] : m \in g.bad}}
              \cup {<<Dist(n) + 1, "action">> : n \in {n \in Reach : \E m \in g.succ[n] : <<n, m>> \in g.wrong}}
              \cup {<<Dist(n), "deadlock">> : n \in {n \in Reach : g.deadlock /\ g.succ[n] = {}}}
Errors == InitErrors \cup StepErrors
Plain == \A m, n \in Nodes : g.fp[m] = g.fp[n] => m = n

Complete ==
    Plain /\ result = "ok" =>
        /\ DOMAIN seen = Reach
        /\ Errors = {}
        /\ generated = Cardinality(g.init) + Sum([n \in Reach |-> Cardinality(g.succ[n])], Reach)
        /\ level = 1 + CHOOSE d \in 0..Cardinality(Nodes) : \A n \in Reach : Dist(n) <= d + 1 /\ \E m \in Reach : Dist(m) = d + 1

(* An error found is one of the first level's: an initial state's come
   first, the successors' of a level before the deadlocks of the next, and
   a deadlock at a level may be found before the successors' errors of
   that level. *)
Shortest ==
    Plain /\ result \notin {"running", "ok"} =>
        /\ <<trace, result>> \in Errors
        /\ InitErrors # {} => <<trace, result>> \in InitErrors
        /\ \A x \in Errors : x[1] >= trace \/ (x[2] = "deadlock" /\ x[1] = trace - 1)
        /\ result = "deadlock" => \A x \in Errors : x[2] # "deadlock" => x[1] > trace

Levels == Plain => \A n \in DOMAIN seen : seen[n] = Dist(n)

(* Under a view, the classes seen and the states kept for them. *)
Kept == /\ \A f \in DOMAIN seen : g.fp[rep[f]] = f /\ rep[f] \notin g.out
        /\ result = "ok" => \A f \in DOMAIN seen : \A m \in g.succ[rep[f]] :
                                In(rep[f], m) => g.fp[m] \in DOMAIN seen

Terminates == <>(result # "running")
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
================================================================================
