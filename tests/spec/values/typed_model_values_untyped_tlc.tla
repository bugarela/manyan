---- MODULE typed_model_values_untyped_tlc ----
\* As TLC: a typed model value compares with an untyped one and with one of
\* its type; p_ (two characters) and xy_1 (_ not second) are untyped.
EXTENDS Naturals, TLC
CONSTANTS p_1, p_2, P_1, a, p_, xy_1
ASSUME PrintT(<<p_1 = a, a = p_1, p_1 = p_2, p_1 \in {p_1, p_2}, p_1 \in {a}, p_1 \in {}>>)
ASSUME PrintT(<<p_ = 1, xy_1 = "s", 1 \in {p_, xy_1}, P_1 = P_1, [x \in {p_1, p_2} |-> 1][p_2]>>)
ASSUME PrintT(<<{p_2, a, p_1}, ToString(p_1), p_ \in Nat, xy_1 \in 1..3>>)
====
CONSTANTS p_1 = p_1 p_2 = p_2 P_1 = P_1 a = a p_ = p_ xy_1 = xy_1
