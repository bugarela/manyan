---- MODULE BookInstance ----
\* Specifying Systems 17.8, The Semantics of Instantiation: I!D is D with
\* N's definitions expanded (17.5.3), each primed occurrence of a variable
\* of N in an ENABLED renamed to a symbol the ENABLED binds, then each other
\* substituted. Each invariant is the book's value at x = FALSE.
EXTENDS Naturals
-------- MODULE N --------
VARIABLES u, v
\* p. 336: I!G == LAMBDA w, A : ENABLED (A \/ ({$u, w}' = {x, w}))
G(w, A) == ENABLED (A \/ ({u, w}' = {u, w}))
\* p. 336: I!C == ENABLED (($u' = x) /\ ($v' # x)), TRUE; I!B(I!A) FALSE
A == (u' = u) /\ (v' \in {u, ~u}) /\ (v' # v)
B(d) == ENABLED d
C == B(A)
\* the tlaplus list's WeirdEnabled: no prime of u is written here
Try(Op(_)) == ENABLED Op(u)
K(w) == ENABLED (w' = TRUE /\ u' = FALSE)
P(Op(_)) == ENABLED (Op(u) /\ u' = FALSE)
Q(Op(_)) == ENABLED (Op(u) /\ u = FALSE)
G9(w) == ENABLED (w' = TRUE /\ u' = FALSE)
H9 == G9(u)
H3 == Try(LAMBDA y : u' = TRUE /\ y' = FALSE)
D2(y) == u' = y
H4 == Try(D2)
L == LET W == u' IN ENABLED (W = TRUE /\ u' = FALSE)
L2 == ENABLED (LET W == u' IN W = TRUE /\ u' = FALSE)
==========================
VARIABLE x
I == INSTANCE N WITH u <- x, v <- x
Init == x = FALSE
Next == UNCHANGED x
BookG == I!G(x, FALSE)
BookC == I!C
BookBA == ~I!B(I!A)
\* ENABLED (x' = FALSE /\ x' = TRUE): the prime is the argument's (TLC: TRUE)
Weird == ~I!Try(LAMBDA y : x' = FALSE /\ y' = TRUE)
Arg == I!K(x)
OwnPrime == I!P(LAMBDA y : y' = TRUE)
Unprimed == I!Q(LAMBDA y : y' = TRUE)
Both == ~I!Try(LAMBDA y : y' = TRUE /\ y' = FALSE)
FromModule == ~I!H9
Lambda == ~I!H3
Named == I!H4
Let == ~I!L
LetIn == ~I!L2
\* as properties, whose ENABLED atoms ref proves (enabledAt_marked)
AlwaysBookG == []BookG
AlwaysBookC == []BookC
AlwaysBookBA == []BookBA
AlwaysWeird == []Weird
AlwaysArg == []Arg
AlwaysOwnPrime == []OwnPrime
AlwaysUnprimed == []Unprimed
AlwaysBoth == []Both
AlwaysFromModule == []FromModule
AlwaysLambda == []Lambda
AlwaysNamed == []Named
AlwaysLet == []Let
AlwaysLetIn == []LetIn
====
