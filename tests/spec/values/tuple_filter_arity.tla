---- MODULE tuple_filter_arity ----
\* A filter over tuples that TLC computes at once leaves out a tuple, or a
\* function on 1..n, of another length, its predicate not evaluated; a
\* value that is no tuple is TLC's error (ValueSemanticsCases' PredTuple*,
\* TLC 1.8.0 at 5e4bb0c).
EXTENDS Naturals, TLC
ASSUME PrintT({<<a, b>> \in {<<1, 2>>, <<1, 2, 3>>, <<1>>, <<>>} : TRUE})
ASSUME PrintT({<<a, b>> \in {[i \in 1..2 |-> i], [i \in 1..3 |-> i]} : a = 1})
ASSUME PrintT({<<a, b>> \in {<<1, 1, 3>>, <<2, 1>>} : 1 \div (a - b) = 1})
ASSUME PrintT(<<1, 2, 3>> \in {<<a, b>> \in {<<1, 2>>, <<1, 2, 3>>} : TRUE})
ASSUME PrintT({{<<a, b>> \in {<<1, 2, 3>>} : TRUE}, {}})
ASSUME PrintT({<<a, b>> \in {7} : TRUE})
====
CHECK_DEADLOCK FALSE
