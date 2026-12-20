--------------------------------- MODULE MCFmt ---------------------------------
(* Every expression of two constructors over x and y, each binary one with
   a leaf on one side, list items and CASE values among them x with a
   trailing comment; and the comment cursor on every placement of up to
   three comments around two spans. *)
EXTENDS Fmt

X == Var("x")
Y == Var("y")
XC == [X EXCEPT !.tc = TRUE]
Atoms == {X}
Node(k, as) == [kind |-> k, args |-> as]
Op(o, as) == [kind |-> "op", op |-> o, args |-> as]
List(o, as) == [kind |-> "list", op |-> o, args |-> as]

Grow(S) ==
    S \cup {Op(o, <<e>>) : o \in {"~", "-.", "ENABLED", "[]", "'"}, e \in S}
      \cup {Op(o, p) : o \in {"+", "/\\", "\\/", "=", "=>"}, p \in S \X S}
      \cup {Node("if", p) : p \in {<<X, e, X>> : e \in S} \cup {<<X, X, e>> : e \in S}}
      \cup {Node("case", p) : p \in {<<X, e>> : e \in S} \cup {<<X, XC, Y, e>> : e \in S} \cup {<<X, e, Y, X>> : e \in S}}
      \cup {Node(k, p) : k \in {"let", "exists", "choose"}, p \in {<<X, e>> : e \in S}}
      \cup {Node("let", <<e, X>>) : e \in S}
      \cup {Node("label", <<e>>) : e \in S}
      \cup {List(o, p) : o \in Junctions,
                         p \in {<<e>> : e \in S} \cup {<<e, a>> : e \in S, a \in {X, XC}} \cup {<<a, e>> : e \in S, a \in {X, XC}}}

AllExprs == Grow(Grow(Atoms))

(* Two spans on lines 2 and 4 (positions 10 and 20), with 0..3 comments at
   distinct sorted positions before, between, trailing, or after the spans. *)
TwoSpans == <<[pos |-> 10, eline |-> 2], [pos |-> 20, eline |-> 4]>>
Com(p, l, inl) == [pos |-> p, line |-> l, inline |-> inl]
ComPool == {Com(5, 1, FALSE), Com(12, 2, TRUE), Com(15, 3, FALSE), Com(22, 4, TRUE), Com(25, 5, FALSE)}

AllCommentCases ==
    {[spans |-> TwoSpans, comments |-> <<>>]}
    \cup {[spans |-> TwoSpans, comments |-> <<c1>>] : c1 \in ComPool}
    \cup {[spans |-> TwoSpans, comments |-> p] :
             p \in {q \in ComPool \X ComPool : q[1].pos < q[2].pos}}
    \cup {[spans |-> TwoSpans, comments |-> t] :
             t \in {q \in ComPool \X ComPool \X ComPool : q[1].pos < q[2].pos /\ q[2].pos < q[3].pos}}
================================================================================
CONSTANT Exprs <- AllExprs
CONSTANT CommentCases <- AllCommentCases
SPECIFICATION Spec
INVARIANT RoundTrip Idempotent LineCommentsEnd CommentsPreserved
CHECK_DEADLOCK FALSE
