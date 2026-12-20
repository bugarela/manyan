------------------------------ MODULE Tableau ---------------------------------
(* How Manyan simplifies and expands a temporal formula into a tableau
   (manyan.c, tf_new, particles, expand and tnode_expand) and accepts a
   behavior with it (tnode_admits, tnode_defers, accept_component's
   eventualities). A formula is in negation normal form over literals (a
   predicate, its negation, or true/false). Simplify folds as tf_new does:
   a junction with a constant, a repeated conjunct or disjunct that is not
   [] or <> of something, [][]A and <><>A.

   A tableau node is a particle, as TLC's TBPar: every formula it holds,
   ()F among them for F required of the next state. The particles of a set
   of terms (particles, as TBPar.particleClosure) add the parts of each
   alpha, A and B of A /\ B, A and ()[]A of []A, and each alpha of the
   formulas' closure (tf_triples) whose parts are in; a set with a literal
   and its negation has none, but FALSE is kept, and its node admits no
   state. Then a beta, A \/ B or <>A (parts A and ()<>A), with neither part
   in is split, the particles of each part; with none left, each beta of the
   closure with a part in is added. The initial nodes are the particles of
   Simplify(phi), a node's successors those of the F of its ()F. A node
   admits a state where its literals hold, and defers <>A where it has
   ()<>A and not A.

   On a lasso, a behavior that loops back from its last state, a position
   and a node admitting its state make a node of the product, its
   successors the next position with each successor node. The tableau
   accepts the lasso when a strongly connected component of the product,
   reachable from an initial node at the first position, has an edge
   inside and, for each eventuality <>A, a node that does not defer it.
   It must accept exactly the lassos the unsimplified formula holds on.
   A product node of the empty particle has nothing left to do: TLC stops
   at it, without fairness, as at a finite counterexample (live_build_at,
   live_cuts), so every lasso through it must satisfy the formula.

   particles splits the first open beta in the order of its terms, which
   tf_binary's shape of the formula sets; the model splits the one CHOOSE
   picks, and other orders, which may give other particles, are not
   checked. Without a tableau (tf_tableau false) a node is keyed by its
   literals and ()F only (tnode_quotient); that is not modelled. *)
EXTENDS Integers, Sequences

CONSTANTS Formulas,   \* [op, args]: op "p", "~p", "q", "~q", "true", "false", or "and", "or", "always", "eventually"
          Lassos      \* [w, loop]: w a sequence of the sets of predicates true in each state

VARIABLE phi   \* the formula checked
vars == <<phi>>

Lit(op) == [op |-> op, args |-> <<>>]
IsLit(f) == f.args = <<>>
Neg(op) == CASE op = "p" -> "~p" [] op = "~p" -> "p" [] op = "q" -> "~q" [] op = "~q" -> "q"

RECURSIVE Simplify(_)
Simplify(f) ==
    CASE IsLit(f) -> f
      [] f.op \in {"always", "eventually"} ->
            LET a == Simplify(f.args[1])
            IN IF a.op = f.op THEN a ELSE [op |-> f.op, args |-> <<a>>]
      [] f.op = "and" ->
            LET a == Simplify(f.args[1])
                b == Simplify(f.args[2])
            IN CASE a.op = "false" \/ b.op = "false" -> Lit("false")
                 [] a.op = "true" -> b
                 [] b.op = "true" \/ (a = b /\ a.op \notin {"always", "eventually"}) -> a
                 [] OTHER -> [op |-> "and", args |-> <<a, b>>]
      [] f.op = "or" ->
            LET a == Simplify(f.args[1])
                b == Simplify(f.args[2])
            IN CASE a.op = "true" \/ b.op = "true" -> Lit("true")
                 [] a.op = "false" -> b
                 [] b.op = "false" \/ (a = b /\ a.op \notin {"always", "eventually"}) -> a
                 [] OTHER -> [op |-> "or", args |-> <<a, b>>]

Nx(f) == [op |-> "next", args |-> <<f>>]
Alpha(f) == f.op \in {"and", "always"}
Beta(f) == f.op \in {"or", "eventually"}
Part(f) == IF f.op \in {"and", "or"} THEN f.args[2] ELSE Nx(f)

(* The formulas f is made of, f included (tf_triples). *)
RECURSIVE Sub(_)
Sub(f) == {f} \cup UNION {Sub(f.args[i]) : i \in DOMAIN f.args}

RECURSIVE Down(_), Up(_, _)
Down(T) == LET U == T \cup UNION {{f.args[1], Part(f)} : f \in {f \in T : Alpha(f)}}
           IN IF U = T THEN T ELSE Down(U)
Up(T, alphas) == LET U == T \cup {f \in alphas : f.args[1] \in T /\ Part(f) \in T}
                 IN IF U = T THEN T ELSE Up(U, alphas)
Consistent(T) == \A f \in T : f.op \in {"p", "q"} => Lit(Neg(f.op)) \notin T

RECURSIVE Particles(_, _)
Particles(terms, closure) ==
    LET T == Up(Down(terms), {g \in closure : Alpha(g)})
        open == {g \in T : Beta(g) /\ g.args[1] \notin T /\ Part(g) \notin T}
        met == {g \in closure : Beta(g) /\ g \notin T /\ (g.args[1] \in T \/ Part(g) \in T)}
    IN CASE ~Consistent(T) -> {}
         [] open # {} -> LET b == CHOOSE b \in open : TRUE
                         IN Particles(T \cup {b.args[1]}, closure) \cup Particles(T \cup {Part(b)}, closure)
         [] met # {} -> Particles(T \cup met, closure)
         [] OTHER -> {T}

(* The nodes of the formulas F (expand). *)
Expand(F) == Particles(F, UNION {Sub(f) : f \in F})
Lits(n) == {f \in n : IsLit(f)}
Succs(n) == Expand({f.args[1] : f \in {f \in n : f.op = "next"}})

(* The tableau: its nodes reachable from N, each with its successors. *)
RECURSIVE Grow(_)
Grow(tab) == LET new == (UNION {tab[n] : n \in DOMAIN tab}) \ DOMAIN tab
             IN IF new = {} THEN tab
                ELSE Grow([n \in DOMAIN tab \cup new |-> IF n \in DOMAIN tab THEN tab[n] ELSE Succs(n)])
Tableau(N) == Grow([n \in N |-> Succs(n)])

Defers(n, e) == Nx(e) \in n /\ e.args[1] \notin n

(* The tableau numbered, for the products: each node's literals, its
   successors, the eventualities it defers, and whether it is initial or
   the empty particle. *)
RECURSIVE ToSeq(_)
ToSeq(S) == IF S = {} THEN <<>> ELSE LET x == CHOOSE x \in S : TRUE IN <<x>> \o ToSeq(S \ {x})
Numbered(init, evs) ==
    LET tab == Tableau(init)
        ns == ToSeq(DOMAIN tab)
        Ix(n) == CHOOSE i \in DOMAIN ns : ns[i] = n
    IN [i \in DOMAIN ns |-> [lits |-> {f.op : f \in Lits(ns[i])}, succ |-> {Ix(m) : m \in tab[ns[i]]},
                             defers |-> {e \in evs : Defers(ns[i], e)}, init |-> ns[i] \in init,
                             empty |-> ns[i] = {}]]

-------------------------------------------------------------------------------
(* The lasso l: its states l.w, the last followed by the one at l.loop. *)
After(l, i) == IF i < Len(l.w) THEN i + 1 ELSE l.loop

Holds(l, op, i) == CASE op \in {"p", "q"} -> op \in l.w[i]
                     [] op \in {"~p", "~q"} -> Neg(op) \notin l.w[i]
                     [] OTHER -> op = "true"
Admits(l, lits, i) == \A op \in lits : Holds(l, op, i)

(* The product of the numbered tableau T with l: its nodes a position and
   a tableau node admitting its state. *)
Step(T, l, x) == {<<After(l, x[1]), m>> : m \in {m \in T[x[2]].succ : Admits(l, T[m].lits, After(l, x[1]))}}
RECURSIVE Closure(_, _, _)   \* the product nodes reachable from X, X included
Closure(T, l, X) == LET Y == X \cup UNION {Step(T, l, x) : x \in X}
                    IN IF Y = X THEN X ELSE Closure(T, l, Y)
Product(T, l) == Closure(T, l, {<<1, n>> : n \in {n \in DOMAIN T : T[n].init /\ Admits(l, T[n].lits, 1)}})

(* Whether the product has a component with an edge inside, each
   eventuality met. *)
Accepts(T, evs, P, l) ==
    LET Reach == [x \in P |-> Closure(T, l, Step(T, l, x))]   \* by one edge or more
        Accepting(x) == LET C == {y \in Reach[x] : x \in Reach[y]}
                        IN /\ x \in Reach[x]
                           /\ \A e \in evs : \E y \in C : e \notin T[y[2]].defers
    IN \E x \in P : Accepting(x)

(* The formula g on the lasso l from position i. *)
RECURSIVE Sat(_, _, _)
Sat(l, g, i) ==
    LET Future == (i..Len(l.w)) \cup (l.loop..Len(l.w))
    IN CASE g.op = "true" -> TRUE
         [] g.op = "false" -> FALSE
         [] IsLit(g) -> Holds(l, g.op, i)
         [] g.op = "and" -> Sat(l, g.args[1], i) /\ Sat(l, g.args[2], i)
         [] g.op = "or" -> Sat(l, g.args[1], i) \/ Sat(l, g.args[2], i)
         [] g.op = "always" -> \A j \in Future : Sat(l, g.args[1], j)
         [] g.op = "eventually" -> \E j \in Future : Sat(l, g.args[1], j)

Init == phi \in Formulas
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

(* The tableau of phi accepts exactly the lassos phi holds on; and a
   product that reaches the empty particle, which TLC takes as a finite
   counterexample (live_build_at), is on a lasso phi holds on. *)
Same == LET evs == {e \in Sub(Simplify(phi)) : e.op = "eventually"}
            T == Numbered(Expand({Simplify(phi)}), evs)
        IN \A l \in Lassos :
               LET P == Product(T, l)
                   sat == Sat(l, phi, 1)
               IN /\ Accepts(T, evs, P, l) = sat
                  /\ (\E x \in P : T[x[2]].empty) => sat
================================================================================
