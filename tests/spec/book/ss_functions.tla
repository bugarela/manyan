---- MODULE ss_functions ----
\* book: Specifying Systems, 6.2-6.4, 16.1.7-16.1.8: silly expressions, recursion, functions, EXCEPT, records.
\* book: expected — every ASSUME holds: "No error has been found", exit 0.
EXTENDS Reals, Sequences, FiniteSets, Bags, TLC

\* book: §6.2 p67
ASSUME (0 # 0) => (0 * (3 \div 0) = 3)
ASSUME (0 # 0) => (0 * (3 / 0) = 3)
ASSUME FALSE => (0 * (3 \div 0) = 3)
\* book: §6.3 p67
ASSUME (LET fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1] IN <<fact[0], fact[1], fact[5]>>) = (<<1, 1, 120>>)
\* book: §6.4 p70
ASSUME (LET Card(S) == LET CS[T \in SUBSET S] == IF T = {} THEN 0 ELSE 1 + CS[T \ {CHOOSE x \in T : TRUE}] IN CS[S] IN <<Card({}), Card({1}), Card({"a", "b", "c"})>>) = (<<0, 1, 3>>)
\* book: §6.4 p71
ASSUME (LET IsPartialOrder(R(_, _), S) == (\A x, y, z \in S : R(x, y) /\ R(y, z) => R(x, z)) /\ (\A x \in S : ~R(x, x)) IN <<IsPartialOrder(>, 0..4), IsPartialOrder(>=, 0..4), IsPartialOrder(<, {1, 2})>>) = (<<TRUE, FALSE, TRUE>>)
ASSUME LET IsPartialOrder(_ \prec _, S) == (\A x, y, z \in S : (x \prec y) /\ (y \prec z) => (x \prec z)) /\ (\A x \in S : ~(x \prec x)) IN IsPartialOrder(>, 0..4)
ASSUME Tail(<<1, 2, 3>>) = [i \in 1..(Len(<<1, 2, 3>>) - 1) |-> <<1, 2, 3>>[i + 1]]
\* book: §16.1.7 p302
ASSUME (DOMAIN [x \in {1, 2} |-> x * 10]) = ({1, 2})
ASSUME ([x \in {1, 2} |-> x * 10][2]) = (20)
ASSUME ([n \in Nat |-> n + 1][5]) = (6)
ASSUME DOMAIN [n \in Nat |-> n + 1] = Nat
ASSUME (LET f == [x \in {1, 2, 3} |-> x] IN [f EXCEPT ![1] = 7, ![2] = 8]) = (<<7, 8, 3>>)
ASSUME LET f == [x \in {1, 2, 3} |-> x] IN [f EXCEPT ![1] = 7, ![2] = 8] = [x \in DOMAIN f |-> IF x = 2 THEN 8 ELSE IF x = 1 THEN 7 ELSE f[x]]
ASSUME LET f == <<1, 2, 3>> IN [f EXCEPT ![5] = 7, ![6] = 8] = f
ASSUME (LET f == <<1, 2, 3>> IN [f EXCEPT ![5] = 7]) = (<<1, 2, 3>>)
ASSUME LET f == <<1, 2, 3>> IN [f EXCEPT ![2] = 7, ![2] = 8] = [f EXCEPT ![2] = 8]
ASSUME (LET f == <<1, 2, 3>> IN [f EXCEPT ![2] = 7, ![2] = 8]) = (<<1, 8, 3>>)
ASSUME (LET f == <<<<1, 2>>, <<3, 4>>>> IN [f EXCEPT ![2][1] = 9]) = (<<<<1, 2>>, <<9, 4>>>>)
ASSUME (LET f == <<<<1, 2>>, <<3, 4>>>> IN [f EXCEPT ![2][1] = @ + 10]) = (<<<<1, 2>>, <<13, 4>>>>)
ASSUME (LET f == <<1, 2, 3>> IN [f EXCEPT ![2] = @ * 5, ![2] = @ + 1]) = (<<1, 11, 3>>)
ASSUME (LET f == <<1, 2, 3>> IN [f EXCEPT ![5] = @ + 1]) = (<<1, 2, 3>>)
ASSUME (LET f == [<<a, b>> \in {1, 2} \X {3, 4} |-> a + b] IN <<f[1, 3], f[<<2, 4>>]>>) = (<<4, 6>>)
ASSUME [m, n \in 0..1, r \in {5} |-> m + n + r] = [<<m, n, r>> \in (0..1) \X (0..1) \X {5} |-> m + n + r]
\* book: §16.1.7 p303
ASSUME [m, n \in 0..1, r \in {5} |-> m + n + r] # [<<m, n>> \in (0..1) \X (0..1), r \in {5} |-> m + n + r]
ASSUME DOMAIN [<<m, n>> \in (0..1) \X (0..1), r \in {5} |-> m + n + r] = ((0..1) \X (0..1)) \X {5}
ASSUME ([<<m, n>> \in (0..1) \X (0..1), r \in {5} |-> m + n + r][<<1, 1>>, 5]) = (7)
ASSUME ([m, n \in 0..1, r \in {5} |-> m + n + r][1, 1, 5]) = (7)
ASSUME LET f == [x \in {1, 2} |-> x] g == [x \in {2, 1} |-> IF x = 1 THEN 1 ELSE 2] IN f = g
ASSUME ~([x \in {1, 2} |-> x] = [x \in {1, 2, 3} |-> x])
\* book: §16.1.7 p304
ASSUME ([{1, 2} -> {0, 1}]) = ({<<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>})
ASSUME (Cardinality([{1, 2, 3} -> {0, 1}])) = (8)
ASSUME ([{} -> {0, 1}]) = ({<<>>})
ASSUME ([{1} -> {}]) = ({})
ASSUME (DOMAIN [x \in {} |-> 1]) = ({})
ASSUME [x \in {} |-> 1] = <<>>
ASSUME (LET f[x \in 0..3] == IF x = 0 THEN 0 ELSE x + f[x - 1] IN f) = ((0 :> 0 @@ 1 :> 1 @@ 2 :> 3 @@ 3 :> 6))
ASSUME (LET f[x \in 0..3] == IF x = 0 THEN 0 ELSE x + f[x - 1] IN f[3]) = (6)
ASSUME (LET f[x \in {1, 2}, y \in {3}] == x * y IN f) = ((<<1, 3>> :> 3 @@ <<2, 3>> :> 6))
ASSUME (LET f[x \in {1, 2}, y \in {3}] == x * y IN <<f[1, 3], f[2, 3]>>) = (<<3, 6>>)
ASSUME LET f == <<<<1, 2>>, <<3, 4>>>> IN [f EXCEPT ![2][1] = 9] = [f EXCEPT ![2] = [@ EXCEPT ![1] = 9]]
ASSUME LET f == <<1, 2>> IN [f EXCEPT ![1] = 5, ![2] = @ + 10] = [[f EXCEPT ![1] = 5] EXCEPT ![2] = @ + 10]
\* book: §16.1.8 p305
ASSUME [fo |-> 7, ba |-> 8] = [x \in {"fo", "ba"} |-> IF x = "fo" THEN 7 ELSE 8]
ASSUME ([fo |-> 7, ba |-> 8].ba) = (8)
ASSUME ([fo |-> 7, ba |-> 8]["fo"]) = (7)
ASSUME (DOMAIN [fo |-> 7, ba |-> 8]) = ({"ba", "fo"})
ASSUME ([a : {1, 2}, b : {"x"}]) = ({[a |-> 1, b |-> "x"], [a |-> 2, b |-> "x"]})
ASSUME ([a : {}, b : {1}]) = ({})
ASSUME [a |-> 1, b |-> 2] \in [a : Nat, b : Nat]
ASSUME ~([a |-> 1, b |-> 2, c |-> 3] \in [a : Nat, b : Nat])
ASSUME ([[a |-> 1, b |-> 2] EXCEPT !.a = 5]) = ([a |-> 5, b |-> 2])
ASSUME [[a |-> 1, b |-> 2] EXCEPT !.a = 5] = [[a |-> 1, b |-> 2] EXCEPT !["a"] = 5]
ASSUME ([<<[a |-> 1], [a |-> 2]>> EXCEPT ![2].a = 9]) = (<<[a |-> 1], [a |-> 9]>>)
ASSUME ([[a |-> <<1, 2>>] EXCEPT !.a[2] = @ + 1]) = ([a |-> <<1, 3>>])
ASSUME ([[a |-> 1] EXCEPT !.b = 5]) = ([a |-> 1])
====
