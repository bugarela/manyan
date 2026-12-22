---- MODULE SeqFactsBad ----
\* open: Start Step Top Count Grows Joined
\* Each a false claim of SeqFacts' queue, S not empty.
EXTENDS Naturals, Sequences
CONSTANT S
VARIABLE q
TypeOK == q \in Seq(S)
Init == q = <<>>
Push == \E x \in S: q' = Append(q, x)
Pop == q # <<>> /\ q' = Tail(q)
Next == Push \/ Pop
THEOREM Start == Init => q # <<>>
  BY DEF Init
THEOREM Step == TypeOK /\ Next => q' # <<>>
  BY DEF TypeOK, Next, Push, Pop
THEOREM Top == TypeOK => Head(q) \in S
  BY DEF TypeOK
THEOREM Count == TypeOK => Len(q) > 0
  BY DEF TypeOK
THEOREM Grows == TypeOK /\ Push => Len(q') = Len(q)
  BY DEF TypeOK, Push
THEOREM Joined == TypeOK => q \o q = q
  BY DEF TypeOK
====
