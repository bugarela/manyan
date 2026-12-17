---- MODULE ss_logic ----
\* book: Specifying Systems, Ch.1 (1.1-1.3) and 16.1.1/16.1.3: propositional and predicate logic, moderate interpretation.
\* book: expected — every ASSUME holds: "No error has been found", exit 0.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* book: §1.1 p9
ASSUME \A F, G \in BOOLEAN : (F /\ G) = (F = TRUE /\ G = TRUE)
ASSUME (<<TRUE /\ TRUE, TRUE /\ FALSE, FALSE /\ TRUE, FALSE /\ FALSE>>) = (<<TRUE, FALSE, FALSE, FALSE>>)
ASSUME (<<TRUE \/ TRUE, TRUE \/ FALSE, FALSE \/ TRUE, FALSE \/ FALSE>>) = (<<TRUE, TRUE, TRUE, FALSE>>)
ASSUME (<<~TRUE, ~FALSE>>) = (<<FALSE, TRUE>>)
\* book: §1.1 p10
ASSUME (<<TRUE => TRUE, TRUE => FALSE, FALSE => TRUE, FALSE => FALSE>>) = (<<TRUE, FALSE, TRUE, TRUE>>)
\* book: §1.1 p9
ASSUME (<<TRUE <=> TRUE, TRUE <=> FALSE, FALSE <=> TRUE, FALSE <=> FALSE>>) = (<<TRUE, FALSE, FALSE, TRUE>>)
ASSUME (<<TRUE \equiv FALSE, FALSE \equiv FALSE>>) = (<<FALSE, TRUE>>)
\* book: §1.1 p10
ASSUME \A n \in {0, 2, 4} : (n > 3) => (n > 1)
ASSUME FALSE = ~TRUE
ASSUME \A F, G, H \in BOOLEAN : (~F /\ G => H) = (((~F) /\ G) => H)
ASSUME \A F, G, H \in BOOLEAN : (~F \/ G <=> H) = (((~F) \/ G) <=> H)
ASSUME \A n \in -2..2 : (n > 0 => n - 1 >= 0) = ((n > 0) => (n - 1 >= 0))
ASSUME \A F, G, H \in BOOLEAN : (F /\ (G /\ H)) = ((F /\ G) /\ H) /\ (F \/ (G \/ H)) = ((F \/ G) \/ H)
ASSUME \A F, G \in BOOLEAN : (F /\ G) = (G /\ F) /\ (F \/ G) = (G \/ F)
ASSUME \A x, y \in -3..3 : (x = 2) => (x = 2) \/ (y > 7)
\* book: §1.1 p11
ASSUME \A F, G \in BOOLEAN : F => F \/ G
ASSUME \A F, G \in BOOLEAN : (F => G) <=> (~F \/ G)
ASSUME \A x, y \in -3..3 : (x <= -x + y) <=> (2 * x <= y)
\* book: §1.3 p12
ASSUME ~(\E n \in 0..100 : n ^ 2 = 2)
\* book: §1.3 p13
ASSUME ~(\E x \in {} : TRUE)
ASSUME \A x \in {} : FALSE
ASSUME ~(\E x \in {} : x)
ASSUME \A x \in {} : x
ASSUME \A S \in SUBSET {1, 2, 3} : (\E x \in S : x > 1) <=> ~(\A x \in S : ~(x > 1))
ASSUME \A y \in 0..3 : (\A x \in {2, 3, 7} : x < y ^ x) <=> ((2 < y ^ 2) /\ (3 < y ^ 3) /\ (7 < y ^ 7))
ASSUME \A y \in 0..4 : (\A x \in {2, 3, 7} : x < y ^ x) = (y >= 2)
ASSUME \A S \in SUBSET (1..3) : ((\A x \in S : x > 1) /\ (\A x \in S : x < 3)) <=> (\A x \in S : x > 1 /\ x < 3)
ASSUME \A S \in SUBSET (1..3) : ((\E x \in S : x > 2) \/ (\E x \in S : x < 2)) <=> (\E x \in S : x > 2 \/ x < 2)
\* book: §1.3 p14
ASSUME (\A x \in {1, 2}, y \in {3} : x < y) = (\A x \in {1, 2} : (\A y \in {3} : x < y))
ASSUME (\E w, x, y, z \in {0, 1} : w + x + y + z = 4) = (\E w \in {0, 1} : (\E x \in {0, 1} : (\E y \in {0, 1} : (\E z \in {0, 1} : w + x + y + z = 4))))
ASSUME \E w, x, y, z \in {0, 1} : w + x + y + z = 4
ASSUME (\E n \in 0..5 : n + 1 > n) = (\E x \in 0..5 : x + 1 > x)
\* book: §16.1.1 p293
ASSUME (BOOLEAN) = ({FALSE, TRUE})
ASSUME BOOLEAN = {TRUE, FALSE}
ASSUME (\A x, y \in {1, 2} : x + y > 1) = (\A x \in {1, 2} : (\A y \in {1, 2} : x + y > 1))
ASSUME (\E x, y \in {1, 2}, z \in {5} : x + y + z = 9) = (\E x \in {1, 2} : (\E y \in {1, 2} : (\E z \in {5} : x + y + z = 9)))
ASSUME \E x, y \in {1, 2}, z \in {5} : x + y + z = 9
ASSUME \A <<x, y>> \in {<<1, 2>>, <<3, 4>>} : y = x + 1
ASSUME ~(\A <<x, y>> \in {<<1, 2>>, <<3, 5>>} : y = x + 1)
\* book: §16.1.1 p294
ASSUME \E <<x, y>> \in {<<1, 2>>, <<3, 5>>} : y = x + 2
ASSUME ~(\E <<x, y>> \in {<<1, 2>>, <<3, 5>>} : y = x + 3)
ASSUME \A <<x, y>> \in {} : FALSE
ASSUME ~(\E <<x, y>> \in {} : TRUE)
ASSUME \E <<x, y>> \in {<<1, 2, 3>>, <<4, 5>>} : TRUE
\* book: §16.1.3 p297
ASSUME FALSE => 2
ASSUME ~(FALSE /\ 2)
ASSUME TRUE \/ 2
ASSUME FALSE => <<5>>
ASSUME ~(FALSE /\ <<5>>)
ASSUME LET tnat == [n \in Nat |-> TRUE] IN (-1 \in Nat) => tnat[-1]
ASSUME LET tnat == [n \in 0..3 |-> TRUE] IN \A n \in 0..3 : tnat[n]
====
