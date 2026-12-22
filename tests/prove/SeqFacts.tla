---- MODULE SeqFacts ----
EXTENDS Naturals, Sequences
CONSTANT S
VARIABLE q
TypeOK == q \in Seq(S)
Init == q = <<>>
Push == \E x \in S: q' = Append(q, x)
Pop == q # <<>> /\ q' = Tail(q)
Next == Push \/ Pop
THEOREM Start == Init => TypeOK
  BY DEF Init, TypeOK
THEOREM Step == TypeOK /\ Next => TypeOK'
  BY DEF TypeOK, Next, Push, Pop
THEOREM Top == TypeOK /\ q # <<>> => Head(q) \in S
  BY DEF TypeOK
THEOREM Count == TypeOK => Len(q) \in Nat
  BY DEF TypeOK
THEOREM Grows == TypeOK /\ Push => Len(q') = Len(q) + 1
  BY DEF TypeOK, Push
THEOREM Joined == TypeOK => q \o q \in Seq(S)
  BY DEF TypeOK
====
