---- MODULE walk ----
\* live_walk over the components pem_search accepts: lazy sets made in the
\* state an invariant reads, read in it again and again.
EXTENDS Integers, Sequences, FiniteSets
VARIABLE g
N == 1..3
Into(T) == {e \in N \X N : e[2] \in T}
One == [strong : BOOLEAN, enabled : SUBSET N, step : {Into(T) : T \in SUBSET N}]
Init == g \in [succ : {<<{2}, {3}, {2}>>, <<{2,3}, {1,3}, {1,2}>>}, init : {{1}},
              evs : {{}, {[nodes |-> {3}, action |-> FALSE]},
                     {[nodes |-> {3}, action |-> FALSE], [nodes |-> {1, 2}, action |-> TRUE]}},
              fairs : {<<f>> : f \in One}]
Next == UNCHANGED g
R == 40
Edges(C, succ) == {e \in C \X C : e[2] \in succ[e[1]]}

RECURSIVE Closure(_, _, _)
Closure(X, S, succ) == LET Y == X \cup UNION {succ[n] \cap S : n \in X}
                       IN IF Y = X THEN X ELSE Closure(Y, S, succ)
Reach(m, S, succ) == Closure(succ[m] \cap S, S, succ)   \* by one edge or more

Components(S, succ) == {{n \in S : n = m \/ (n \in Reach(m, S, succ) /\ m \in Reach(n, S, succ))} : m \in S}
Reachable == Closure(g.init, DOMAIN g.succ, g.succ)

Strong == {i \in 1..Len(g.fairs) : g.fairs[i].strong}
Ways == [Strong -> BOOLEAN]
Blocked(w) == {n \in DOMAIN g.succ : \E i \in Strong : w[i] /\ n \in g.fairs[i].enabled}
PemSucc(w) == [n \in DOMAIN g.succ |-> IF n \in Blocked(w) THEN {} ELSE g.succ[n]]
FairEdge(f, e) == e \in f.step \/ (~f.strong /\ e[1] \notin f.enabled)
PemAccepted(w) ==
    {C \in Components(Reachable, PemSucc(w)) :
        /\ Edges(C, PemSucc(w)) # {}
        /\ \A i \in 1..Len(g.fairs) :
               (i \in Strong /\ w[i]) \/ \E e \in Edges(C, PemSucc(w)) : FairEdge(g.fairs[i], e)}

Ordered(S) == [i \in 1..Cardinality(S) |-> CHOOSE n \in S : Cardinality({m \in S : m < n}) = i - 1]

Conds == {<<"e", d>> : d \in g.evs} \cup {<<"f", i>> : i \in 1..Len(g.fairs)}
MetBy(e) == {<<"e", d>> : d \in {d \in g.evs : d.action /\ e[1] \in d.nodes}}
            \cup {<<"f", i>> : i \in {i \in 1..Len(g.fairs) : FairEdge(g.fairs[i], e)}}

Walk(C, entry) ==
    LET Succ == [n \in C |-> Ordered(g.succ[n] \cap C)]
        Turn(w) == LET ks == Succ[w.cur]
                       m == w.met \cup MetBy(<<w.cur, ks[1]>>)
                   IN IF m # w.met THEN [w EXCEPT !.met = m, !.to = ks[1]] ELSE [w EXCEPT !.to = 0]
        RECURSIVE Loop(_)
        Loop(w) == IF Conds \subseteq w.met THEN w
                   ELSE LET t == Turn(w) IN IF t.to = 0 THEN t ELSE Loop([t EXCEPT !.cur = t.to])
        start == {<<"f", i>> : i \in {i \in Strong : \A e \in Edges(C, g.succ) : ~FairEdge(g.fairs[i], e)}}
    IN Loop([cur |-> entry, met |-> start, to |-> 0])
Rank3(w) == Cardinality({i \in Strong : ~w[i]})
Q3 == LET ways == {w \in Ways : PemAccepted(w) # {}} IN IF ways = {} THEN {} ELSE PemAccepted(CHOOSE w \in ways : \A v \in ways : Rank3(w) <= Rank3(v))
Inv == \A C \in Q3 : \A entry \in C : \A k \in 1..R : Walk(C, entry).cur \in C
====
INIT Init
NEXT Next
INVARIANT Inv
