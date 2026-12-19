---- MODULE book_junction ----
\* options: -strict
\* semantics: TLAPS defines A /\ B as IF A THEN (IF B THEN TRUE ELSE FALSE) ELSE FALSE, so a FALSE B decides it whatever A is (and \/, => alike), where TLC fails
\* TRUE /\ 0 is IF 0 THEN TRUE ELSE FALSE, which TLA+ leaves open: TLC's error.
EXTENDS TLC
ASSUME PrintT(<<0 /\ FALSE, 0 \/ TRUE, "a" /\ FALSE, {} \/ TRUE, 0 => TRUE>>)
ASSUME PrintT(/\ 0
              /\ 1
              /\ FALSE)
ASSUME PrintT(TRUE /\ 0)
====
