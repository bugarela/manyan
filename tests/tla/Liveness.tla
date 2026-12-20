------------------------------ MODULE Liveness ---------------------------------
(* How Manyan finds a fair cycle in the product of the state graph and a
   property's tableau (manyan.c, scc_search, accept_component, pem_search
   and print_counterexample's live_walk and live_back), on an explicit
   product graph. Its nodes reachable from the initial ones are split into
   strongly connected components; a component is accepted when it has an
   edge inside it, for each eventuality a node that fulfils it, and meets
   each fairness condition in order: a step of the action on an edge
   inside it, or for weak fairness a node where the action is disabled,
   for strong fairness no node where it is enabled. The first condition it
   fails rejects it if weak; if strong, the search goes on in the
   components of its nodes where the action is disabled. There is such a
   component exactly when the graph has a fair cycle that fulfils the
   eventualities.

   With strong fairness the component printed is pem_search's, as TLC's
   error models choose it: for each way of holding each strong condition,
   as its action eventually never enabled ("off") or taken infinitely
   often, in TLC's order, all off first, the components of the graph
   whose nodes enabling an off action have no successors (pem_succs), so
   the components of the graph without those nodes, accepted when
   each condition not off has a step, or for weak fairness a node where
   the action is disabled, on an edge inside. The first way that has one
   gives it; with none the verdict's is printed. Each must be a fair cycle,
   and there is one exactly when the verdict found one.

   live_walk then walks the component from its entry, the root of its
   search, any of its nodes here: it takes an edge meeting a condition not
   yet met as soon as it sees one, an eventuality of a state at a node
   fulfilling it, of an action (eventuality_step) on an edge from one, a
   fairness condition as accept_component's edges meet it; else goes on to
   a node not seen since the last condition met, backing up where there is
   none, until each is met; a strong condition without a step in the
   component is met already. live_back closes the walk by the shortest way
   back to the entry, not by an edge from a node to itself. The cycle
   printed must take only edges of the component and meet every condition
   the component has to; it is the entry stuttering only when the entry
   meets every eventuality and no condition is left.

   A fulfilling node of an eventuality of an action has the action among
   its literals, so each edge from it is a step of the action, as
   tnode_step makes the product. The successors are taken in the order of
   the nodes; a node here is its own state, so live_back, which goes by the
   states of the component, goes by its nodes.

   Not here: the finite counterexample TLC stops at, a path to the empty
   particle (live_build_at), which Tableau checks; a node with several
   tableau nodes of one state, as live_back and drop_repeats see them; and
   simulation's liveness (sim_product, sim_search), which checks the
   product of one behavior by TLC's error models and their promises, a
   search of its own. *)
EXTENDS Integers, Sequences, FiniteSets

CONSTANT Graphs   \* [succ, init, evs, fairs]: succ[n] are n's successors, evs a set of
                  \* eventualities [nodes, action], nodes those fulfilling it, fairs a
                  \* sequence of [strong, enabled, step]: step a set of edges <<m, n>>

VARIABLE g
vars == <<g>>

Edges(C, succ) == {e \in C \X C : e[2] \in succ[e[1]]}

(* The nodes reachable from X, X included, by edges of succ within S. *)
RECURSIVE Closure(_, _, _)
Closure(X, S, succ) == LET Y == X \cup UNION {succ[n] \cap S : n \in X}
                       IN IF Y = X THEN X ELSE Closure(Y, S, succ)
Reach(m, S, succ) == Closure(succ[m] \cap S, S, succ)   \* by one edge or more

Components(S, succ) == {{n \in S : n = m \/ (n \in Reach(m, S, succ) /\ m \in Reach(n, S, succ))} : m \in S}
Reachable == Closure(g.init, DOMAIN g.succ, g.succ)

Fulfils(C, d) == C \cap d.nodes # {}
Step(C, f) == Edges(C, g.succ) \cap f.step # {}
Met(C, f) == Step(C, f) \/ IF f.strong THEN C \cap f.enabled = {} ELSE ~(C \subseteq f.enabled)

(* The components accept_component accepts within C. *)
RECURSIVE Accepted(_)
Accepted(C) ==
    IF Edges(C, g.succ) = {} \/ \E d \in g.evs : ~Fulfils(C, d) THEN {}
    ELSE LET unmet == {i \in 1..Len(g.fairs) : ~Met(C, g.fairs[i])}
         IN IF unmet = {} THEN {C}
            ELSE LET f == g.fairs[CHOOSE i \in unmet : \A j \in unmet : i <= j]
                 IN IF ~f.strong THEN {}
                    ELSE UNION {Accepted(D) : D \in Components(C \ f.enabled, g.succ)}

Found == UNION {Accepted(C) : C \in Components(Reachable, g.succ)}

(* A cycle that goes through exactly the nodes C, and may take every edge
   between them, is fair and fulfils the eventualities. *)
FairCycle(C) == /\ C # {}
                /\ \A m, n \in C : n \in Reach(m, C, g.succ)
                /\ \A d \in g.evs : Fulfils(C, d)
                /\ \A i \in 1..Len(g.fairs) : Met(C, g.fairs[i])

-------------------------------------------------------------------------------
(* pem_search. Strong is the strong conditions in order; a way gives each
   whether it is off. *)
Strong == {i \in 1..Len(g.fairs) : g.fairs[i].strong}
Ways == [Strong -> BOOLEAN]
(* TLC's order of the ways, m = 0 .. 2^k - 1: the j-th of the k strong
   conditions is off where bit k - j of m is clear. *)
Rank(w) == LET k == Cardinality(Strong)
               RECURSIVE Sum(_)
               Sum(S) == IF S = {} THEN 0
                         ELSE LET i == CHOOSE i \in S : TRUE
                              IN 2^(k - Cardinality({j \in Strong : j <= i})) + Sum(S \ {i})
           IN Sum({i \in Strong : ~w[i]})

(* A node enabling an off action has no successors: it is on no cycle. *)
Blocked(w) == {n \in DOMAIN g.succ : \E i \in Strong : w[i] /\ n \in g.fairs[i].enabled}
FairEdge(f, e) == e \in f.step \/ (~f.strong /\ e[1] \notin f.enabled)
PemAccepted(w) ==
    {C \in Components(Reachable \ Blocked(w), g.succ) :
        /\ Edges(C, g.succ) # {}
        /\ \A d \in g.evs : Fulfils(C, d)
        /\ \A i \in 1..Len(g.fairs) :
               (i \in Strong /\ w[i]) \/ \E e \in Edges(C, g.succ) : FairEdge(g.fairs[i], e)}

(* The components whose cycle may be printed. *)
Printed == LET ways == {w \in Ways : PemAccepted(w) # {}}
           IN IF Strong = {} \/ ways = {} THEN Found
              ELSE PemAccepted(CHOOSE w \in ways : \A v \in ways : Rank(w) <= Rank(v))

-------------------------------------------------------------------------------
(* live_walk and live_back in the component C from entry. *)
Ordered(S) == [i \in 1..Cardinality(S) |-> CHOOSE n \in S : Cardinality({m \in S : m < n}) = i - 1]

(* The conditions: <<"e", d>> for an eventuality, <<"f", i>> for a
   fairness condition. *)
Conds == {<<"e", d>> : d \in g.evs} \cup {<<"f", i>> : i \in 1..Len(g.fairs)}
MetAt(n) == {<<"e", d>> : d \in {d \in g.evs : ~d.action /\ n \in d.nodes}}
MetBy(e) == {<<"e", d>> : d \in {d \in g.evs : d.action /\ e[1] \in d.nodes}}
            \cup {<<"f", i>> : i \in {i \in 1..Len(g.fairs) : FairEdge(g.fairs[i], e)}}

Walk(C, entry) ==
    LET Succ == [n \in C |-> Ordered(g.succ[n] \cap C)]
        Fresh == [n \in C |-> 1]
        (* One turn of the loop, w.to the node it goes to, 0 if none. *)
        Turn(w) ==
            LET met0 == w.met
                met == met0 \cup MetAt(w.cur)
                ks == Succ[w.cur]
                RECURSIVE Scan(_, _)   \* the edges from the k-th on: [to, met, next, unseen]
                Scan(k, r) ==
                    IF k > Len(ks) THEN r
                    ELSE LET x == ks[k]
                             m == r.met \cup MetBy(<<w.cur, x>>)
                         IN IF m # met THEN [r EXCEPT !.to = x, !.met = m, !.next = x]
                            ELSE Scan(k + 1, [r EXCEPT !.next = x,
                                                       !.unseen = IF w.where[x] = 1 THEN x ELSE @])
                RECURSIVE BackUp(_, _, _)   \* to a node with a successor not seen
                BackUp(cur, stack, unseen) ==
                    IF unseen # 0 \/ stack = <<>> THEN [cur |-> cur, stack |-> stack, unseen |-> unseen]
                    ELSE LET u == stack[Len(stack)]
                             us == {i \in DOMAIN Succ[u] : w.where[Succ[u][i]] = 1}
                         IN BackUp(u, SubSeq(stack, 1, Len(stack) - 1),
                                   IF us = {} THEN 0 ELSE Succ[u][CHOOSE i \in us : \A j \in us : i <= j])
                s == Scan(1, [to |-> 0, met |-> met, next |-> 0, unseen |-> 0])
            IN CASE Conds \subseteq met -> [w EXCEPT !.met = met, !.to = 0]
                 [] s.to # 0 -> [w EXCEPT !.met = s.met, !.to = s.to, !.reset = TRUE]
                 [] met # met0 -> [w EXCEPT !.met = met, !.to = s.next, !.reset = TRUE]
                 [] OTHER -> LET b == BackUp(w.cur, w.stack, s.unseen)
                             IN [w EXCEPT !.met = met, !.cur = b.cur, !.stack = b.stack, !.to = b.unseen,
                                          !.reset = FALSE, !.where = IF b.unseen = 0 THEN @ ELSE [@ EXCEPT ![b.unseen] = 2]]
        RECURSIVE Loop(_)
        Loop(w) == IF Conds \subseteq w.met THEN w
                   ELSE LET t == Turn(w)
                        IN IF t.to = 0 THEN t
                           ELSE Loop([t EXCEPT !.stack = Append(@, t.cur), !.cur = t.to,
                                               !.where = IF t.reset THEN Fresh ELSE @])
        start == {<<"f", i>> : i \in {i \in Strong : \A e \in Edges(C, g.succ) : ~FairEdge(g.fairs[i], e)}}
        r == Loop([cur |-> entry, stack |-> <<>>, where |-> [Fresh EXCEPT ![entry] = 2],
                   met |-> start, to |-> 0, reset |-> FALSE])
    IN [cyc |-> IF r.stack = <<>> THEN <<>> ELSE SubSeq(r.stack, 2, Len(r.stack)) \o <<r.cur>>, cur |-> r.cur]

(* live_back: the shortest way from n to entry within C, n excluded, by
   no edge from a node to itself. *)
Back(C, n, entry) ==
    LET Out(m) == (g.succ[m] \cap C) \ {m}
        RECURSIVE Ring(_, _)   \* the nodes k steps or fewer from entry
        Ring(k, X) == IF k = 0 THEN X ELSE Ring(k - 1, X \cup {m \in C : Out(m) \cap X # {}})
        Near(m, k) == Out(m) \cap Ring(k - 1, {entry}) # {}
        Dist(m) == CHOOSE k \in 1..Cardinality(C) : Near(m, k) /\ \A j \in 1..k - 1 : ~Near(m, j)
        RECURSIVE Path(_)
        Path(m) == IF entry \in Out(m) THEN <<entry>>
                   ELSE LET x == CHOOSE x \in Out(m) : Dist(x) = Dist(m) - 1 IN <<x>> \o Path(x)
    IN IF n = entry THEN <<>> ELSE Path(n)

-------------------------------------------------------------------------------
Init == g \in Graphs
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

Complete == (Found # {}) = (\E C \in SUBSET Reachable : FairCycle(C))

(* The error models' components are fair cycles, and some way has one
   exactly when the verdict found one. *)
PemSound == Strong # {} =>
                LET ways == {w \in Ways : PemAccepted(w) # {}}
                IN /\ \A w \in ways : \A C \in PemAccepted(w) : FairCycle(C)
                   /\ (ways # {}) = (Found # {})

(* The cycle printed through a component takes its edges and meets what
   it must: an eventuality of a state at a node, of an action on an edge
   from a node fulfilling it, each fairness condition as Met. *)
LassoFair ==
    \A C \in Printed : \A entry \in C :
        LET w == Walk(C, entry)
            cyc == w.cyc \o Back(C, w.cur, entry)
            ns == {cyc[i] : i \in DOMAIN cyc}
            es == {<<IF i = 1 THEN entry ELSE cyc[i - 1], cyc[i]>> : i \in DOMAIN cyc}
            fs == {g.fairs[i] : i \in 1..Len(g.fairs)}
        IN IF cyc = <<>>
           THEN /\ \A d \in g.evs : ~d.action /\ entry \in d.nodes
                /\ \A f \in fs : f.strong /\ ~Step(C, f)
           ELSE /\ cyc[Len(cyc)] = entry
                /\ es \subseteq Edges(C, g.succ)
                /\ \A d \in g.evs : IF d.action THEN \E e \in es : e[1] \in d.nodes ELSE ns \cap d.nodes # {}
                /\ \A f \in fs : \/ es \cap f.step # {}
                                 \/ ~f.strong /\ ~(ns \subseteq f.enabled)
                                 \/ f.strong /\ C \cap f.enabled = {}
================================================================================
