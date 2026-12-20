---- MODULE book_junction_error ----
\* options: -strict
\* semantics: an error in A leaves A some value TLA+ does not say, and IF A THEN (IF FALSE THEN TRUE ELSE FALSE) ELSE FALSE is FALSE whatever it is, where TLC stops on the error
\* As book_junction, for an operand that fails rather than one of
\* another kind, nested or not: a later FALSE decides /\, a later TRUE \/
\* and =>. With nothing to decide it, TLC's error, as without -strict.
EXTENDS Integers, TLC
ASSUME PrintT(<<(0 /\ 1) /\ FALSE, 0 /\ 1 /\ FALSE, (1 \div 0 = 1) /\ FALSE,
                <<1>>[2] \/ TRUE, (0 /\ 1) => TRUE>>)
ASSUME PrintT(TRUE /\ (<<1>>[2] = 1))
====
