---- MODULE ModelApart ----
EXTENDS Naturals
CONSTANT Nil
ASSUME Nil # "nil" /\ Nil # 0 /\ Nil # {} /\ Nil # <<>>
ASSUME Nil \notin Nat /\ Nil \notin {"a", "b"} /\ Nil \notin {1, 2}
VARIABLE x
Init == x = Nil
Next == x' = IF x = Nil THEN 0 ELSE (x + 1) % 3
TypeOK == x = Nil \/ x \in Nat
====
