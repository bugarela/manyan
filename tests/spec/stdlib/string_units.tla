---- MODULE string_units ----
\* Len, Tail, SubSeq count a string's characters as Java's, not its bytes.
EXTENDS Integers, Sequences, TLC
VARIABLE x
ASSUME PrintT(<<Len("é"), Tail("éa"), SubSeq("aé中b", 2, 3), SubSeq("aéb", 3, 3), SubSeq("é", 1, 0)>>)
ASSUME PrintT(<<Len("😀"), Tail("a😀"), SubSeq("a😀b", 2, 3), SubSeq("😀b", 3, 3)>>)
Init == x = ""
Next == Len(x) < 4 /\ x' = x \o "é"
Inv == x # "ééé"
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
