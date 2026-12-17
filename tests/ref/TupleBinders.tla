---- MODULE TupleBinders ----
\* <<a, b>> \in S ranges over the pairs of S (Specifying Systems 16.1.1),
\* in a module that extends nothing: no `..` of Naturals.
VARIABLE x
S == {<<1>>, <<2, 3>>, <<1, 2, 3>>, <<5, 6>>}
Init == x = <<0, 0>>
Next == \E <<a, b>> \in S : x' = <<b, a>>
Inv == x \in {<<0, 0>>, <<3, 2>>, <<6, 5>>} /\ \A <<a, b>> \in S : a # 1
====
