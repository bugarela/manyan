---- MODULE Union ----
\* UNION of a set of sets: of a set written out, and of {e : x \in S};
\* Bounded is a set because the operator it applies is.
EXTENDS Naturals, Sequences
VARIABLE s
Seqs(S, n) == UNION {[1 .. k -> S] : k \in 0 .. n}
Bounded(S, n) == Seqs(S, n)
Init == s = <<>>
Next == \E x \in {0, 1} : Len(s) < 3 /\ s' = Append(s, x)
TypeOK == s \in Bounded({0, 1}, 3)
Bits == s \in UNION {Seqs({0, 1}, 2), {s} \ {<<0, 0, 0>>}, {<<1, 1, 1>>}}
Members == UNION {{Len(s)}, 0 .. 3} = 0 .. 3
====
