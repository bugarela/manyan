---------------------------------- MODULE Fmt ----------------------------------
(* Manyan's canonical TLA+ formatter (manyan.c, fmt_def, fmt_expr,
   fmt_expr_body, fmt_child, needs_parens, will_be_bullet, ends_in_case,
   collect_junction, fmt_trailing, fmt_close_line, fmt_comments_before).

   1. Layout. An expression is built from x and y, the prefix ~, -.,
      ENABLED and [], the postfix ', the infix +, /\, \/, = and =>, the
      open-ended IF/THEN/ELSE, CASE, LET z == d IN b, \E i \in S : b and
      CHOOSE i \in S : b, a label l :: e, and a bullet list of /\ or \/.
      Format prints it as the body of Op == as the code does: tokens with
      their columns, a new line where the code starts one. Width is not
      modelled: an expression fits on its line unless it has a list of two
      items or more, or a CASE of two arms or more (expr_fits's measure
      gives up on both), and a junction that does not fit becomes a list
      of its collected operands. A list item or a CASE arm's value may be x
      or y with a trailing \* comment (fmt_trailing), after which the code
      starts a new line before the next token (fmt_close_line).

      The parser reads TLA+'s precedence intervals, the open-ended forms'
      right operands, and its bullet lists by their columns: a list's item
      ends at a token that starts a line at or left of its bullet. It must
      read Format(e) back as e, with each junction the formatter turns into
      a list read as that list (RoundTrip), formatting that again gives the
      same tokens (Idempotent), and no token follows a \* comment on its
      line (LineCommentsEnd). A one-item list on the left of =>, or of its
      own junction, the code prints bare, and SANY reads its item as taking
      the operator in: (/\ x) => y as /\ (x => y). Those are left out
      (MCFmt's Absorbs); the meaning is kept, as /\ x is x. Left out too is a
      label of a labelled expression, l :: m :: x, which the code prints as
      l :: x, losing m (MCFmt's Relabels). tla_check prints each
      expression's Text and checks that manyan -fmt prints it the same.

   2. Comment-stream preservation: given a sequence of non-overlapping AST
      spans and any sorted stream of comments before, between, trailing, or
      after spans, the formatter's monotonic cursor (fmt_comments_before +
      fmt_trailing + final flush) must emit every comment exactly once in its
      original order (CommentsPreserved). *)
EXTENDS Integers, Sequences

CONSTANTS Exprs,      \* finite set of ASTs to test
          CommentCases \* finite set of [spans, comments] test cases

VARIABLE c   \* [expr, ccase]
vars == <<c>>

-------------------------------------------------------------------------------
(* The operators, as op_table. *)
PREFIX  == "prefix"
INFIX   == "infix"
POSTFIX == "postfix"

Info(n, f, lo, hi, l) == [name |-> n, fix |-> f, lo |-> lo, hi |-> hi, left |-> l]
OpInfo(op) ==
    CASE op = "~"       -> Info("~", PREFIX, 4, 4, FALSE)
      [] op = "ENABLED" -> Info("ENABLED", PREFIX, 4, 15, FALSE)
      [] op = "[]"      -> Info("[]", PREFIX, 4, 15, FALSE)
      [] op = "-."      -> Info("-.", PREFIX, 12, 12, FALSE)
      [] op = "+"       -> Info("+", INFIX, 10, 10, TRUE)
      [] op = "/\\"     -> Info("/\\", INFIX, 3, 3, TRUE)
      [] op = "\\/"     -> Info("\\/", INFIX, 3, 3, TRUE)
      [] op = "="       -> Info("=", INFIX, 5, 5, FALSE)
      [] op = "=>"      -> Info("=>", INFIX, 1, 1, FALSE)
      [] op = "'"       -> Info("'", POSTFIX, 15, 15, FALSE)
Junctions == {"/\\", "\\/"}

Var(n) == [kind |-> "var", name |-> n, tc |-> FALSE]

Core(e) == IF e.kind = "label" THEN e.args[1] ELSE e   \* a label is a flag on its expression
IsList(e) == Core(e).kind = "list" /\ Len(Core(e).args) >= 2    \* is_bullet_list
IsJunction(e) == Core(e).kind \in {"op", "list"} /\ Core(e).op \in Junctions
IsOpenEnded(e) == e.kind \in {"label", "if", "case", "let", "exists", "choose"}

(* Whether e cannot be printed on one line: expr_fits's measure. *)
RECURSIVE Breaks(_)
Breaks(e) == \/ IsList(e)
             \/ e.kind = "case" /\ Len(e.args) > 2
             \/ e.kind # "var" /\ \E i \in DOMAIN e.args : Breaks(e.args[i])

WillBeBullet(e, flat) ==
    /\ ~flat /\ IsJunction(e)
    /\ ~(Core(e).kind = "list" /\ Len(Core(e).args) = 1)
    /\ IsList(e) \/ Breaks(e)

RECURSIVE EndsInCase(_)
EndsInCase(e) ==
    CASE e.kind = "case" -> TRUE
      [] e.kind = "if" -> EndsInCase(e.args[3])
      [] e.kind \in {"let", "exists", "choose"} -> EndsInCase(e.args[2])
      [] e.kind = "label" -> EndsInCase(e.args[1])
      [] e.kind = "op" -> EndsInCase(e.args[Len(e.args)])
      [] OTHER -> FALSE

RECURSIVE Collect(_, _)
Collect(e, op) ==
    IF e.kind = "op" /\ e.op = op /\ Len(e.args) = 2 THEN Collect(e.args[1], op) \o <<e.args[2]>>
    ELSE IF e.kind = "list" /\ e.op = op /\ Len(e.args) >= 2 THEN e.args
    ELSE <<e>>

(* needs_parens: whether child ch of p is parenthesized. *)
NeedsParens(ch, p, isRight, flat, openOk) ==
    IF ch.kind = "label" THEN TRUE
    ELSE IF IsList(ch) \/ WillBeBullet(ch, flat) THEN ~(p.fix = INFIX /\ isRight /\ openOk /\ p.name = "=>")
    ELSE IF IsOpenEnded(ch) THEN ~(p.fix = INFIX /\ isRight /\ openOk)
    ELSE IF ch.kind = "var" THEN FALSE
    ELSE LET ci == OpInfo(ch.op)
         IN CASE p.fix = POSTFIX -> TRUE
              [] p.fix = PREFIX ->
                   IF ci.fix = INFIX THEN
                       IF p.name = "~" THEN TRUE ELSE ~(ci.lo > p.hi)
                   ELSE IF ci.fix = PREFIX THEN
                       IF p.name = "-." /\ ci.name = "-." THEN TRUE
                       ELSE IF p.name = "ENABLED" THEN ~(ci.lo > p.hi)
                       ELSE IF ci.lo > p.hi THEN FALSE
                       ELSE IF ci.name = p.name /\ p.name \in {"~", "[]"} THEN FALSE
                       ELSE TRUE
                   ELSE p.hi >= 15   \* as SANY, ENABLED x' is a precedence conflict
              [] OTHER ->   \* INFIX parent
                   IF ~isRight THEN
                       IF ci.fix = INFIX THEN
                           IF ci.lo > p.hi THEN FALSE
                           ELSE IF ci.name = p.name /\ p.left THEN FALSE
                           ELSE TRUE
                       ELSE IF ci.fix = PREFIX THEN ~(p.hi < ci.lo)
                       ELSE FALSE
                   ELSE
                       IF ci.fix = INFIX THEN ~(ci.lo > p.hi)
                       ELSE IF ci.fix = PREFIX THEN
                           IF ci.name = "-." /\ p.hi >= 12 THEN TRUE
                           ELSE IF (~openOk \/ p.left) /\ p.hi >= ci.lo THEN TRUE
                           ELSE FALSE
                       ELSE FALSE

-------------------------------------------------------------------------------
(* The output: tokens [s, nl, col], nl when the token starts a line. The
   state also has the column, and lc when the line ends in a \* comment. *)
Put(st, s) == [st EXCEPT !.t = Append(@, [s |-> s, nl |-> st.nl, col |-> st.col]),
                         !.col = @ + Len(s), !.nl = FALSE]
Sp(st) == [st EXCEPT !.col = @ + 1]
Nl(st, ind) == [st EXCEPT !.col = ind, !.nl = TRUE, !.lc = FALSE]       \* fmt_nl
Close(st, ind) == IF st.lc THEN Nl(st, ind) ELSE st                    \* fmt_close_line
Trailing(st, e) == IF e.kind = "var" /\ e.tc THEN [Put(Sp(Sp(st)), "\\* c") EXCEPT !.lc = TRUE] ELSE st

RECURSIVE F(_, _, _, _, _), Child(_, _, _, _, _, _, _), Bullets(_, _, _, _, _),
          Inline(_, _, _, _, _, _), Arms(_, _, _, _, _)

Child(st, ch, p, isRight, ind, flat, openOk) ==   \* fmt_child
    LET open == isRight /\ openOk
    IN IF NeedsParens(ch, p, isRight, flat, open)
       THEN LET s == Put(st, "(") IN Put(Close(F(s, ch, s.col, flat, TRUE), ind), ")")
       ELSE F(st, ch, ind, flat, open)

(* A list's items from the i-th, its bullets at column bcol. *)
Bullets(st, op, items, i, bcol) ==
    LET s == Sp(Put(st, op))
        s2 == Trailing(F(s, items[i], s.col, FALSE, TRUE), items[i])
    IN IF i = Len(items) THEN s2 ELSE Bullets(Nl(s2, bcol), op, items, i + 1, bcol)

(* A junction on one line, from its i-th operand. *)
Inline(st, op, items, i, ind, openOk) ==
    IF i > Len(items) THEN st
    ELSE LET s == IF i = 1 THEN st ELSE Sp(Put(Sp(st), op))
         IN Inline(Child(s, items[i], OpInfo(op), i > 1, ind, TRUE, IF i = Len(items) THEN openOk ELSE FALSE),
                   op, items, i + 1, ind, openOk)

(* The arms of a CASE from the j-th; c0 the column of CASE. *)
Arms(st, e, j, c0, fits) ==
    IF 2 * j > Len(e.args) THEN st
    ELSE LET g == e.args[2 * j - 1]
             v == e.args[2 * j]
             s1 == IF j = 1 THEN Sp(Put(st, "CASE"))
                   ELSE IF fits THEN Sp(Put(Sp(st), "[]"))
                   ELSE Sp(Put(Nl(st, c0 + 2), "[]"))
             s2 == Sp(Put(Sp(Close(F(s1, g, c0 + 5, fits, TRUE), c0 + 5)), "->"))
             par == EndsInCase(v) /\ 2 * j < Len(e.args)
             s3 == IF par
                   THEN LET s == Put(s2, "(")
                        IN Put(Close(F(s, v, IF IsList(v) THEN s.col ELSE c0 + 5, fits, TRUE), c0 + 5), ")")
                   ELSE F(s2, v, IF IsList(v) THEN s2.col ELSE c0 + 5, fits, TRUE)
         IN Arms(IF fits THEN s3 ELSE Trailing(s3, v), e, j + 1, c0, fits)

(* z == d, as fmt_def prints a definition at indent ind. *)
Def(st, d, ind) ==
    LET s == Put(Sp(Put(st, "z")), "==")
    IN IF ~IsList(d) /\ ~Breaks(d) THEN F(Sp(s), d, ind, TRUE, TRUE)
       ELSE F(Nl(s, ind + 4), d, ind + 4, FALSE, TRUE)

F(st, e, ind, flat, openOk) ==   \* fmt_expr
    CASE e.kind = "label" ->
           F(Sp(Put(Sp(Put(st, "l")), "::")), e.args[1], ind, flat, openOk)
      [] e.kind = "var" -> Put(st, e.name)
      [] e.kind = "list" /\ Len(e.args) = 1 ->
           LET s == Sp(Put(st, e.op)) IN F(s, e.args[1], s.col, flat, TRUE)
      [] e.kind = "list" ->
           IF flat THEN Inline(st, e.op, e.args, 1, ind, openOk) ELSE Bullets(st, e.op, e.args, 1, st.col)
      [] e.kind = "op" /\ e.op \in Junctions ->
           LET items == Collect(e.args[1], e.op) \o <<e.args[2]>>
           IN IF ~flat /\ Breaks(e) THEN Bullets(st, e.op, items, 1, st.col)
              ELSE Inline(st, e.op, items, 1, ind, openOk)
      [] e.kind = "op" /\ OpInfo(e.op).fix = PREFIX ->
           LET s == Put(st, IF e.op = "-." THEN "-" ELSE e.op)
           IN Child(IF e.op = "ENABLED" THEN Sp(s) ELSE s, e.args[1], OpInfo(e.op), TRUE, ind, flat, openOk)
      [] e.kind = "op" /\ OpInfo(e.op).fix = POSTFIX ->
           IF e.args[1].kind = "var" THEN Put(F(st, e.args[1], ind, flat, FALSE), e.op)
           ELSE LET s == Put(st, "(")
                IN Put(Put(Close(F(s, e.args[1], s.col, flat, TRUE), ind), ")"), e.op)
      [] e.kind = "op" ->
           LET p == OpInfo(e.op)
               fits == flat \/ ~Breaks(e)
               s == Put(Sp(Close(Child(st, e.args[1], p, FALSE, ind, fits, FALSE), ind)), e.op)
               r == e.args[2]
           IN IF fits \/ (~WillBeBullet(r, FALSE) /\ ~Breaks(r))
              THEN Child(Sp(s), r, p, TRUE, ind, fits, openOk)
              ELSE Child(Nl(s, ind + 4), r, p, TRUE, ind + 4, FALSE, openOk)
      [] e.kind = "if" ->
           IF flat \/ ~Breaks(e)
           THEN LET s1 == F(Sp(Put(st, "IF")), e.args[1], ind, TRUE, TRUE)
                    s2 == F(Sp(Put(Sp(s1), "THEN")), e.args[2], ind, TRUE, TRUE)
                IN F(Sp(Put(Sp(s2), "ELSE")), e.args[3], ind, TRUE, TRUE)
           ELSE LET c0 == st.col
                    s1 == F(Sp(Put(st, "IF")), e.args[1], c0 + 3, FALSE, TRUE)
                    s2 == F(Sp(Put(Nl(s1, c0), "THEN")), e.args[2], c0 + 5, FALSE, TRUE)
                IN F(Sp(Put(Nl(s2, c0), "ELSE")), e.args[3], c0 + 5, FALSE, TRUE)
      [] e.kind = "case" ->
           Arms(st, e, 1, st.col, flat \/ (Len(e.args) = 2 /\ ~Breaks(e)))
      [] e.kind = "let" ->
           LET c0 == st.col
               s == Def(Sp(Put(st, "LET")), e.args[1], c0 + 4)
           IN IF flat \/ ~Breaks(e)
              THEN F(Sp(Put(Sp(Close(s, c0)), "IN")), e.args[2], ind, TRUE, TRUE)
              ELSE F(Sp(Sp(Put(Nl(s, c0), "IN"))), e.args[2], c0 + 4, FALSE, TRUE)
      [] e.kind \in {"exists", "choose"} ->
           LET fits == flat \/ ~Breaks(e)
               s == F(Sp(Put(Sp(Put(Sp(Put(st, IF e.kind = "exists" THEN "\\E" ELSE "CHOOSE")), "i")), "\\in")),
                      e.args[1], ind, fits, TRUE)
           IN IF fits THEN F(Sp(Put(Sp(s), ":")), e.args[2], ind, TRUE, TRUE)
              ELSE F(Nl(Put(Sp(s), ":"), ind + 4), e.args[2], ind + 4, FALSE, TRUE)

Start(col, nl) == [t |-> <<>>, col |-> col, nl |-> nl, lc |-> FALSE]

(* Op == e, as fmt_def prints it: the tokens of e. *)
Format(e) == IF ~IsList(e) /\ ~Breaks(e) THEN F(Start(6, FALSE), e, 0, TRUE, TRUE).t
             ELSE F(Start(4, TRUE), e, 4, FALSE, TRUE).t

RECURSIVE Spaces(_)
Spaces(n) == IF n <= 0 THEN "" ELSE " " \o Spaces(n - 1)
RECURSIVE Lines(_, _, _)
Lines(ts, i, end) == IF i > Len(ts) THEN ""
                     ELSE (IF ts[i].nl THEN "\n" \o Spaces(ts[i].col) ELSE Spaces(ts[i].col - end))
                          \o ts[i].s \o Lines(ts, i + 1, ts[i].col + Len(ts[i].s))
(* The definition as text, as the code prints it (tla_check). *)
Text(e) == "Op ==" \o Lines(Format(e), 1, 5)

-------------------------------------------------------------------------------
(* A TLA+ parser of the tokens, with SANY's bullet lists: fence is the
   column of the innermost list, and a token that starts a line at or left
   of it ends the list's item. Returns [ok, node, pos]. *)
Vis(ts, pos, fence) == pos <= Len(ts) /\ ~(ts[pos].nl /\ ts[pos].col <= fence)
Tok(ts, pos, fence) == IF Vis(ts, pos, fence) THEN ts[pos].s ELSE "$end"
Err(pos) == [ok |-> FALSE, node |-> "err", pos |-> pos]
PrefixOps == {"~", "-", "ENABLED", "[]"}
InfixOps  == {"+", "/\\", "\\/", "=", "=>"}

RECURSIVE ParsePrec(_, _, _, _), ParseAtom(_, _, _), ParseArms(_, _, _, _), ParseItems(_, _, _, _, _),
          ParsePostfix(_, _, _, _), ParseLoop(_, _, _, _, _)

Expect(ts, pos, fence, t) == Tok(ts, pos, fence) = t

ParseArms(ts, pos, fence, args) ==
    LET g == ParsePrec(ts, pos, 0, fence)
    IN IF ~g.ok \/ ~Expect(ts, g.pos, fence, "->") THEN Err(g.pos)
       ELSE LET v == ParsePrec(ts, g.pos + 1, 0, fence)
                as == args \o <<g.node, v.node>>
            IN IF ~v.ok THEN v
               ELSE IF Expect(ts, v.pos, fence, "[]") THEN ParseArms(ts, v.pos + 1, fence, as)
               ELSE [ok |-> TRUE, node |-> [kind |-> "case", args |-> as], pos |-> v.pos]

ParseItems(ts, pos, col, fence, items) ==
    LET op == ts[pos].s
        it == ParsePrec(ts, pos + 1, 0, col)
        is == Append(items, it.node)
    IN IF ~it.ok THEN it
       ELSE IF Vis(ts, it.pos, fence) /\ ts[it.pos].s = op /\ ts[it.pos].nl /\ ts[it.pos].col = col
       THEN ParseItems(ts, it.pos, col, fence, is)
       ELSE [ok |-> TRUE, node |-> [kind |-> "list", op |-> op, args |-> is], pos |-> it.pos]

(* Two expressions with the keyword k between them, made into the node mk. *)
Two(ts, pos, fence, k, mk(_, _)) ==
    LET a == ParsePrec(ts, pos, 0, fence)
    IN IF ~a.ok \/ ~Expect(ts, a.pos, fence, k) THEN Err(a.pos)
       ELSE LET b == ParsePrec(ts, a.pos + 1, 0, fence)
            IN IF ~b.ok THEN b ELSE [ok |-> TRUE, node |-> mk(a.node, b.node), pos |-> b.pos]

ParseAtom(ts, pos, fence) ==
    LET t == Tok(ts, pos, fence)
    IN CASE t = "(" ->
              LET r == ParsePrec(ts, pos + 1, 0, fence)
              IN IF r.ok /\ Expect(ts, r.pos, fence, ")") THEN [r EXCEPT !.pos = @ + 1] ELSE Err(r.pos)
         [] t = "IF" ->
              LET a == ParsePrec(ts, pos + 1, 0, fence)
              IN IF ~a.ok \/ ~Expect(ts, a.pos, fence, "THEN") THEN Err(a.pos)
                 ELSE Two(ts, a.pos + 1, fence, "ELSE", LAMBDA b, d : [kind |-> "if", args |-> <<a.node, b, d>>])
         [] t = "CASE" -> ParseArms(ts, pos + 1, fence, <<>>)
         [] t = "LET" ->
              IF Expect(ts, pos + 1, fence, "z") /\ Expect(ts, pos + 2, fence, "==")
              THEN Two(ts, pos + 3, fence, "IN", LAMBDA d, b : [kind |-> "let", args |-> <<d, b>>])
              ELSE Err(pos)
         [] t \in {"\\E", "CHOOSE"} ->
              IF Expect(ts, pos + 1, fence, "i") /\ Expect(ts, pos + 2, fence, "\\in")
              THEN Two(ts, pos + 3, fence, ":",
                       LAMBDA s, b : [kind |-> IF t = "\\E" THEN "exists" ELSE "choose", args |-> <<s, b>>])
              ELSE Err(pos)
         [] t = "l" ->
              IF Expect(ts, pos + 1, fence, "::")
              THEN LET b == ParsePrec(ts, pos + 2, 0, fence)
                   IN IF b.ok THEN [b EXCEPT !.node = [kind |-> "label", args |-> <<b.node>>]] ELSE b
              ELSE Err(pos)
         [] t \in Junctions -> ParseItems(ts, pos, ts[pos].col, fence, <<>>)
         [] t \in PrefixOps ->
              LET op == IF t = "-" THEN "-." ELSE t
                  info == OpInfo(op)
                  adjNeg == t = "-" /\ Tok(ts, pos + 1, fence) = "-"   \* would lex as --
                  sameRep == t \in {"~", "[]"} /\ Tok(ts, pos + 1, fence) = t   \* ~ ~ and [] [] chain
                  sub == ParsePrec(ts, pos + 1, IF sameRep THEN info.lo ELSE info.hi + 1, fence)
              IN IF adjNeg THEN Err(pos)
                 ELSE IF ~sub.ok THEN sub
                 ELSE [sub EXCEPT !.node = [kind |-> "op", op |-> op, args |-> <<sub.node>>]]
         [] t \in {"x", "y"} ->
              IF pos + 1 <= Len(ts) /\ ts[pos + 1].s = "\\* c"
              THEN [ok |-> TRUE, node |-> [Var(t) EXCEPT !.tc = TRUE], pos |-> pos + 2]
              ELSE [ok |-> TRUE, node |-> Var(t), pos |-> pos + 1]
         [] OTHER -> Err(pos)

ParsePostfix(ts, node, pos, fence) ==
    IF Tok(ts, pos, fence) = "'"
    THEN ParsePostfix(ts, [kind |-> "op", op |-> "'", args |-> <<node>>], pos + 1, fence)
    ELSE [ok |-> TRUE, node |-> node, pos |-> pos]

ParseLoop(ts, lhs, pos, minPrec, fence) ==
    LET t == Tok(ts, pos, fence)
    IN IF t \notin InfixOps THEN [ok |-> TRUE, node |-> lhs, pos |-> pos]
       ELSE LET info == OpInfo(t)
            IN IF info.lo < minPrec THEN [ok |-> TRUE, node |-> lhs, pos |-> pos]
               ELSE LET rhs == ParsePrec(ts, pos + 1, info.hi + 1, fence)
                        u == Tok(ts, rhs.pos, fence)
                        \* a non-associative chain of overlapping precedence: SANY's error
                        badChain == ~info.left /\ u \in InfixOps /\ OpInfo(u).hi >= info.lo /\ OpInfo(u).lo <= info.hi
                    IN IF ~rhs.ok THEN rhs
                       ELSE IF badChain THEN Err(rhs.pos)
                       ELSE ParseLoop(ts, [kind |-> "op", op |-> t, args |-> <<lhs, rhs.node>>], rhs.pos, minPrec, fence)

ParsePrec(ts, pos, minPrec, fence) ==
    LET a == ParseAtom(ts, pos, fence)
    IN IF ~a.ok THEN a
       ELSE LET pf == IF a.node.kind = "var" \/ Tok(ts, pos, fence) = "("
                      THEN ParsePostfix(ts, a.node, a.pos, fence) ELSE a
            IN ParseLoop(ts, pf.node, pf.pos, minPrec, fence)

(* The parser skips comments: each is read with the x or y before it. *)
Parse(ts) ==
    LET r == ParsePrec(ts, 1, 0, -1)
    IN IF r.ok /\ r.pos = Len(ts) + 1 THEN [ok |-> TRUE, node |-> r.node]
       ELSE [ok |-> FALSE, node |-> "err"]

(* The AST the formatter prints e as: a junction that does not fit, a list
   of its collected operands. *)
RECURSIVE Canon(_)
Canon(e) ==
    IF e.kind = "var" THEN e
    ELSE IF e.kind = "op" /\ e.op \in Junctions /\ Breaks(e)
    THEN LET items == Collect(e.args[1], e.op) \o <<e.args[2]>>
         IN [kind |-> "list", op |-> e.op, args |-> [i \in DOMAIN items |-> Canon(items[i])]]
    ELSE [e EXCEPT !.args = [i \in DOMAIN e.args |-> Canon(e.args[i])]]

-------------------------------------------------------------------------------
(* Comment-stream preservation model (fmt_comments_before + fmt_trailing).
   A comment is [pos, line, inline]; a span is [pos, eline]. *)
RECURSIVE TakeBefore(_, _, _)
TakeBefore(cs, ci, limit) ==
    IF ci <= Len(cs) /\ cs[ci].pos < limit
    THEN LET r == TakeBefore(cs, ci + 1, limit)
         IN [ci |-> r.ci, out |-> <<cs[ci]>> \o r.out]
    ELSE [ci |-> ci, out |-> <<>>]

RECURSIVE TakeTrailing(_, _, _)
TakeTrailing(cs, ci, line) ==
    IF ci <= Len(cs) /\ cs[ci].line = line /\ cs[ci].inline
    THEN LET r == TakeTrailing(cs, ci + 1, line)
         IN [ci |-> r.ci, out |-> <<cs[ci]>> \o r.out]
    ELSE [ci |-> ci, out |-> <<>>]

RECURSIVE WalkSpans(_, _, _, _)
WalkSpans(spans, cs, i, ci) ==
    IF i > Len(spans) THEN TakeBefore(cs, ci, 9999).out
    ELSE LET b == TakeBefore(cs, ci, spans[i].pos)
             t == TakeTrailing(cs, b.ci, spans[i].eline)
         IN b.out \o t.out \o WalkSpans(spans, cs, i + 1, t.ci)

-------------------------------------------------------------------------------
(* Each expression with no comment case, and each comment case alone. *)
Init == c \in [expr : Exprs, ccase : {[spans |-> <<>>, comments |-> <<>>]}] \cup
              [expr : {Var("x")}, ccase : CommentCases]
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

Formatted == Format(c.expr)
Parsed    == Parse(Formatted)

RoundTrip         == Parsed.ok /\ Parsed.node = Canon(c.expr)
Idempotent        == Parsed.ok /\ Format(Parsed.node) = Formatted
LineCommentsEnd   == \A i \in 1..Len(Formatted) - 1 : Formatted[i].s = "\\* c" => Formatted[i + 1].nl
CommentsPreserved == WalkSpans(c.ccase.spans, c.ccase.comments, 1, 1) = c.ccase.comments
================================================================================
