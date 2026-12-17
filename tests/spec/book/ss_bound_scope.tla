---- MODULE ss_bound_scope ----
\* book: §16.1.1 p.294 — "In these expressions, S and the Si lie outside the scope of the
\* book: quantifier's bound identifiers"; likewise {e : y1 \in S1, ...} (§16.1.6 p.301).
\* book: expected — semantic error "Unknown operator: `x'" (SANY, Manyan, TLC agree); exit 150.
\* Today: ref answers TRUE for the expression.
EXTENDS Naturals
ASSUME \E x \in {1, 2}, y \in {x} : TRUE
====
