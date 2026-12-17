---- MODULE ss_choose_case ----
\* book: Specifying Systems, 6.6, 16.1.2, 16.1.4, 16.1.5: CHOOSE, IF/CASE, LET.
\* book: expected — every ASSUME holds: "No error has been found", exit 0.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* book: §16.1.2 p295
ASSUME (CHOOSE <<x, y>> \in {<<1, 2>>, <<3, 3>>} : x = y) = (<<3, 3>>)
ASSUME (CHOOSE <<x, y>> \in {<<1, 2, 3>>, <<3, 3>>} : TRUE) = (<<3, 3>>)
ASSUME (CHOOSE x \in {1, 2, 3} : x > 2) = (3)
ASSUME (CHOOSE x \in 1..5 : x * x = 9) = (CHOOSE x \in 1..5 : x + x = 6)
ASSUME (CHOOSE x \in {1, 2} : TRUE) = (CHOOSE y \in {2, 1} : y = y)
ASSUME (CHOOSE x \in {1, 2} : TRUE) \in {1, 2}
\* book: §16.1.4 p298
ASSUME \A n \in -3..3 : (CASE n >= 0 -> "e1" [] n <= 0 -> "e2") = (IF n > 0 THEN "e1" ELSE IF n < 0 THEN "e2" ELSE (CASE n >= 0 -> "e1" [] n <= 0 -> "e2"))
ASSUME (<<CASE 1 >= 0 -> "e1" [] 1 <= 0 -> "e2", CASE -1 >= 0 -> "e1" [] -1 <= 0 -> "e2">>) = (<<"e1", "e2">>)
ASSUME (CASE 0 >= 0 -> "e1" [] 0 <= 0 -> "e2") \in {"e1", "e2"}
ASSUME (CASE 0 >= 0 -> "e1" [] 0 <= 0 -> "e1") = ("e1")
ASSUME (CASE FALSE -> 1 [] 1 = 2 -> 2 [] OTHER -> 3) = (3)
ASSUME (CASE TRUE -> 1 [] OTHER -> 3) = (1)
ASSUME (<<IF TRUE THEN 1 ELSE 2, IF FALSE THEN 1 ELSE 2>>) = (<<1, 2>>)
\* book: §16.1.5 p299
ASSUME (LET sq(i) == i * i IN sq(1) + sq(2) + sq(3)) = (14)
ASSUME (LET a == 1 b == a + 1 IN b) = (2)
====
