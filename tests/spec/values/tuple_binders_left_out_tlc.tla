---- MODULE tuple_binders_left_out_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
S == {<<1>>, <<2, 3>>, <<4, 5, 6>>}
ASSUME PrintT(\E <<a, b>> \in S : a = 2)
ASSUME PrintT(\E <<a, b>> \in {<<1>>} : TRUE)
ASSUME PrintT(\A <<a, b>> \in S : a = 2)
ASSUME PrintT(\A <<a, b>> \in {[k |-> 1], <<2, 3>>} : a = 2)
ASSUME PrintT(\E <<a, b>> \in S, c \in {5} : a + c = 7)
ASSUME PrintT(CHOOSE <<a, b>> \in S : TRUE)
ASSUME PrintT({<<a, b>> \in S : TRUE})
ASSUME PrintT({<<a, b>> \in {[k |-> 1], <<2, 3>>} : a = 2})
ASSUME PrintT({<<a, b>> \in {1} \X {2} \X {3} : TRUE} = {})
ASSUME PrintT({42 : <<a, b>> \in S})
ASSUME PrintT(DOMAIN [<<a, b>> \in S |-> 42])
ASSUME PrintT([<<a, b>> \in S |-> 42][<<4, 5, 6>>])
ASSUME PrintT([<<a, b>> \in {[k |-> 1]} |-> 42][[k |-> 1]])
ASSUME PrintT(DOMAIN [<<a, b>> \in {<<1, 2, 3>>}, c \in {4} |-> 42])
ASSUME PrintT(LET f[<<a, b>> \in S] == 42 IN f[<<1>>])
====
CHECK_DEADLOCK FALSE
