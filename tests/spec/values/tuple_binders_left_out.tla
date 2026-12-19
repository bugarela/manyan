---- MODULE tuple_binders_left_out ----
\* options: -strict
\* A tuple of names bound to an element that is a function but not a tuple
\* of as many parts (a shorter or longer tuple, a record of another number
\* of fields; of as many, TLA+ does not say, as it does not say whether a
\* string is a number, and TLC's error stands).
\* semantics: \A, \E, CHOOSE and a filter range over the n-tuples of S
\* (Specifying Systems 16.1.1, 16.1.2, 16.1.6: \E <<a, b>> \in S : p is
\* \E a, b : <<a, b>> \in S /\ p), so they leave such an element out; a map
\* or a function gives the names the parts of CHOOSE <<a, b>> : y = <<a, b>>
\* (16.1.6, 16.1.7), unspecified there, and a body that reads none has its
\* value. TLC fails ("Argument mismatch in operator application", "which
\* does not match its formal parameter"), but for a filter it computes at
\* once.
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
