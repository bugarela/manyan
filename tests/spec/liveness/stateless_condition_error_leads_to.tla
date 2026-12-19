---- MODULE stateless_condition_error_leads_to ----
\* model-checker-hardening manyan-032: the condition of an IF in a
\* property reads x through a definition that filters a set; building the
\* set fails, comparing 1 with a record. Manyan, trying the condition
\* without a state as it translated the property, read x from no state.
\* TLC reports the comparison in the initial state; here under ~>.
EXTENDS Integers
VARIABLE x
Variant(t, v) == [s \in {t} |-> v]
VariantFilter(t, S) == {f[t] : f \in {e \in S : t \in DOMAIN e}}
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == (x = 0) ~> (IF VariantFilter("A", {Variant("A", x), 1})[1] THEN TRUE ELSE TRUE)
====
SPECIFICATION Spec
PROPERTY Prop
