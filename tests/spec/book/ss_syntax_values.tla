---- MODULE ss_syntax_values ----
\* book: Specifying Systems ch.15 — expected: every Ck is TRUE, "No error".
\* Each Ck fails under the reading the book rules out.
EXTENDS Integers, Sequences, TLC
VARIABLE x
\* book: §15.1 p.277 — expected: 63, \b111111 \B111111 \o77 \O77 \h3f \H3f \h3F \H3F all equal; 09001 = 9001
C1 == {\b111111, \B111111, \o77, \O77, \h3f, \H3f, \h3F, \H3F} = {63} /\ 09001 = 9001
\* book: §15.2.1 p.283 — expected: a + b * c is a + (b * c); a - b - c is (a - b) - c
C2 == 2 + 3 * 4 = 14 /\ 10 - 3 - 2 = 5
\* book: §15.2.1 p.284 — expected: function application 16-16 under "." : a + b.c[d]' is a + (((b.c)[d])')
C3 == LET b == [c |-> <<7>>] IN 1 + b.c[1] = 8
\* book: §15.2.1 p.284 — expected: A \X B \X C, (A \X B) \X C, A \X (B \X C) all differ; A \X B \subseteq C is (A \X B) \subseteq C
C4 == /\ {1} \X {2} \X {3} = {<<1, 2, 3>>}
      /\ ({1} \X {2}) \X {3} = {<<<<1, 2>>, 3>>}
      /\ {1} \X ({2} \X {3}) = {<<1, <<2, 3>>>>}
      /\ {1} \X {2} \subseteq {<<1, 2>>}
\* book: §15.2.1 p.285 — expected: IF ... ELSE y - 1 (newline) + 2 means ELSE (y - 1 + 2)
C5 == (IF 2 > 1 THEN 0
                ELSE 1 - 1
      + 2) = 0
\* book: §15.2.1 p.285 — expected: \A x \in S : P(x) (newline) \/ Q means \A x \in S : (P(x) \/ Q)
C6 == ~ \E y \in {} : FALSE
        \/ TRUE
\* book: §15.2.1 table 6 p.271 — expected: ^ (14) binds tighter than prefix - (12), which binds tighter than .. (9) and % (10-11); ~ (4) looser than = (5)
C7 == -2^2 = -4 /\ (-2 .. 0) = {-2, -1, 0} /\ -2 % 3 = 1 /\ ~ 1 = 2
\* book: §15.2.2 p.286 — expected: /\ IF e THEN P (newline) ELSE Q (newline) /\ R : R is not part of ELSE
C8 == \/ IF TRUE THEN FALSE
             ELSE FALSE
      \/ TRUE
\* book: §15.2.2 p.287 — expected: a token right of the column continues the item, one in the column ends the list
C9 == /\ ~ /\ FALSE
            => TRUE
           /\ FALSE
      /\ /\ FALSE
         => TRUE
         /\ FALSE
\* book: §15.2.2 p.287 — expected: a misaligned /\ is infix: ((/\ A) /\ B) /\ C
C10 ==  /\ TRUE
       /\ TRUE
       /\ TRUE
\* book: §15.2.3 p.288 — expected: (* *) comments nest; (**) is a comment
C11 == 1 +(* a (* nested *) b *)2 = (**)3
\* book: §15.2.5 p.289 — expected: a lone - is infix minus; -. is prefix minus
\* (§15.3 maximal munch: HOp(-) would be HOp followed by the lexeme (-), so space it)
C12 == LET HOp(F(_, _)) == F(5, 2)
           Neg(G(_)) == G(4)
       IN HOp( - ) = 3 /\ Neg(-.) = -4
\* book: §15.2.5 p.289 — expected: {x \in S : y \in T} is a subset of S
C13 == LET y == 3 IN {z \in {1, 2} : y \in {3}} = {1, 2}
\* book: §16.1.10 p.308 — expected: "a\\\"b\"" is the five characters a \ " b "
C14 == Len("a\\\"b\"") = 5 /\ "a\\\"b\"" = "a\\" \o "\"b\""
\* book: §15.3 p.290 — expected: WF_x(A) is the five lexemes WF_ x ( A )
Spec == x = 0 /\ [][x' = x]_x /\ WF_x(x' = x)
Inv == x = 0 /\ C1 /\ C2 /\ C3 /\ C4 /\ C5 /\ C6 /\ C7 /\ C8 /\ C9 /\ C10 /\ C11 /\ C12 /\ C13 /\ C14
====
SPECIFICATION Spec
INVARIANT Inv
