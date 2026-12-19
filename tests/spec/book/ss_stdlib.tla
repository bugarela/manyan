---- MODULE ss_stdlib ----
\* options: -strict
\* semantics: TLC fails BagOfAll(LAMBDA x : 0, B), its first argument an operator (18.4)
\* book: Specifying Systems, Ch.18 standard modules, 14.4 TLC module, 11.1 Graphs/BNFGrammars.
\* book: expected — every ASSUME holds: "No error has been found", exit 0.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* book: §18.1 p339
ASSUME (SubSeq(<<1, 2, 3, 4>>, 2, 3)) = (<<2, 3>>)
ASSUME (SubSeq(<<1, 2, 3, 4>>, 1, 4)) = (<<1, 2, 3, 4>>)
ASSUME (SubSeq(<<1, 2, 3, 4>>, 3, 2)) = (<<>>)
ASSUME (SubSeq(<<1, 2, 3, 4>>, 7, 2)) = (<<>>)
ASSUME (SubSeq(<<1, 2, 3, 4>>, 0, -5)) = (<<>>)
ASSUME (SubSeq(<<1, 2, 3, 4>>, 3, 3)) = (<<3>>)
ASSUME (SubSeq("abcd", 2, 3)) = ("bc")
ASSUME (LET PosSubSeq(s) == LET IsPos(n) == n > 0 IN SelectSeq(s, IsPos) IN PosSubSeq(<<0, 3, -2, 5>>)) = (<<3, 5>>)
ASSUME (SelectSeq(<<>>, LAMBDA x : TRUE)) = (<<>>)
\* book: §18.1 p341
ASSUME <<1, 2>> \in Seq({1, 2})
ASSUME ~(<<1, 3>> \in Seq({1, 2}))
ASSUME <<>> \in Seq({})
ASSUME (<<Len(<<>>), Len(<<7, 8, 9>>), Len("abcd")>>) = (<<0, 3, 4>>)
ASSUME (<<1, 2>> \o <<3>>) = (<<1, 2, 3>>)
ASSUME (<<>> \o <<>>) = (<<>>)
ASSUME ("abc" \o "de") = ("abcde")
ASSUME (<<Append(<<1>>, 2), Append(<<>>, <<>>)>>) = (<<<<1, 2>>, <<<<>>>>>>)
ASSUME (<<Head(<<4, 5>>), Tail(<<4, 5>>), Tail(<<4>>)>>) = (<<4, <<5>>, <<>>>>)
ASSUME (Tail("abc")) = ("bc")
ASSUME (SelectSeq(<<1, 2, 3, 4>>, LAMBDA x : x % 2 = 0)) = (<<2, 4>>)
\* book: §18.2 p341
ASSUME (<<IsFiniteSet({1, 2}), IsFiniteSet(SUBSET {1, 2})>>) = (<<TRUE, TRUE>>)
ASSUME ~(IsFiniteSet(Int))
ASSUME (Cardinality(SUBSET (1..4))) = (16)
ASSUME (Cardinality({<<1, 2>>, <<1, 2>>, <<2, 1>>})) = (2)
\* book: §18.3 p342
ASSUME (<<IsABag(<<1, 2>>), IsABag(<<0>>), IsABag([a |-> 3]), IsABag(<<>>), IsABag(<<-1>>)>>) = (<<TRUE, FALSE, TRUE, TRUE, FALSE>>)
ASSUME (BagToSet([a |-> 2, b |-> 1])) = ({"a", "b"})
ASSUME (SetToBag({"a", "b"})) = ([a |-> 1, b |-> 1])
ASSUME (SetToBag({1, 2})) = (<<1, 1>>)
ASSUME (<<BagIn("a", [a |-> 2]), BagIn("b", [a |-> 2])>>) = (<<TRUE, FALSE>>)
ASSUME EmptyBag = <<>>
ASSUME (<<CopiesIn("a", [a |-> 2]), CopiesIn("b", [a |-> 2])>>) = (<<2, 0>>)
ASSUME ([a |-> 2] (+) [a |-> 1, b |-> 3]) = ([a |-> 3, b |-> 3])
ASSUME ([a |-> 2] \oplus [a |-> 1, b |-> 3]) = ([a |-> 3, b |-> 3])
ASSUME ([a |-> 2, b |-> 1] (-) [a |-> 1, b |-> 3]) = ([a |-> 1])
ASSUME ([a |-> 2, b |-> 1] \ominus [a |-> 5, c |-> 1]) = ([b |-> 1])
ASSUME ([a |-> 2] (-) [a |-> 2]) = (<<>>)
ASSUME (BagUnion({[a |-> 1], [a |-> 2, b |-> 1], [b |-> 4]})) = ([a |-> 3, b |-> 5])
ASSUME (BagUnion({})) = (<<>>)
ASSUME BagUnion({[a |-> 1], [b |-> 2]}) = [a |-> 1] (+) [b |-> 2]
ASSUME (<<[a |-> 1] \sqsubseteq [a |-> 2], [a |-> 2] \sqsubseteq [a |-> 1], [a |-> 1] \sqsubseteq [b |-> 1], <<>> \sqsubseteq [a |-> 1]>>) = (<<TRUE, FALSE, FALSE, TRUE>>)
ASSUME (SubBag([a |-> 2])) = ({<<>>, [a |-> 1], [a |-> 2]})
ASSUME (Cardinality(SubBag([a |-> 2, b |-> 1]))) = (6)
ASSUME (SubBag(<<>>)) = ({<<>>})
ASSUME (BagOfAll(LAMBDA x : x % 2, <<3, 1, 2>>)) = ((0 :> 1 @@ 1 :> 5))
ASSUME (BagOfAll(LAMBDA x : 0, [a |-> 2, b |-> 3])) = ((0 :> 5))
ASSUME (BagOfAll(LAMBDA x : x, <<>>)) = (<<>>)
ASSUME (<<BagCardinality(<<>>), BagCardinality([a |-> 2, b |-> 3]), BagCardinality(<<1, 1, 1>>)>>) = (<<0, 5, 3>>)
\* book: §18.4 p344
ASSUME \A a \in -7..7, b \in 1..4 : (a % b \in 0..(b - 1)) /\ (a = b * (a \div b) + (a % b))
ASSUME (<<7 \div 2, 7 % 2, (-7) \div 2, (-7) % 2, (-1) \div 3, (-1) % 3, 0 \div 5, 6 \div 3, -7 \div 2>>) = (<<3, 1, -4, 1, -1, 2, 0, 2, -3>>)
ASSUME (<<2 ^ 3, 2 ^ 0, 0 ^ 3, 1 ^ 0, (-2) ^ 3>>) = (<<8, 1, 0, 1, -8>>)
ASSUME (<<3 .. 5, 5 .. 3, -1 .. 1>>) = (<<3..5, {}, {-1, 0, 1}>>)
ASSUME 3 .. 5 = {3, 4, 5}
ASSUME (<<3 < 5, 5 < 5, 5 <= 5, 6 >= 5, 5 > 5, 2 - 5, -(3), - (-3)>>) = (<<TRUE, FALSE, TRUE, TRUE, FALSE, -3, -3, 3>>)
ASSUME (<<-1 \in Nat, -1 \in Int, 0 \in Nat>>) = (<<FALSE, TRUE, TRUE>>)
\* book: §18.4 p348
ASSUME (-3) \div 2 = -2 /\ (-3) % 2 = 1
\* book: §14.4 p248
ASSUME (Print("x", 5)) = (5)
ASSUME Assert(TRUE, "m")
ASSUME Assert(1 = 1, "m")
ASSUME JavaTime \in Nat
ASSUME (1 :> "ab" @@ 2 :> "cd") = <<"ab", "cd">>
ASSUME (1 :> "ab") = (<<"ab">>)
ASSUME (DOMAIN ("a" :> 1 @@ "b" :> 2)) = ({"a", "b"})
ASSUME ((1 :> 5 @@ 1 :> 6)[1]) = (5)
ASSUME (1 :> 5 @@ 2 :> 6) = [x \in {1, 2} |-> IF x = 1 THEN 5 ELSE 6]
ASSUME ((<<1, 2>> @@ <<7, 8, 9>>)) = (<<1, 2, 9>>)
ASSUME (Permutations({1, 2})) = ({<<1, 2>>, <<2, 1>>})
ASSUME Permutations({"a", "b"}) = {[x \in {"a", "b"} |-> x], ("a" :> "b" @@ "b" :> "a")}
ASSUME Permutations({}) = {<<>>}
\* book: §14.4 p250
ASSUME (SortSeq(<<3, 1, 3, 8>>, >)) = (<<8, 3, 3, 1>>)
ASSUME (SortSeq(<<3, 1, 3, 8>>, <)) = (<<1, 3, 3, 8>>)
ASSUME (LET FastSort(S) == LET MakeSeq[SS \in SUBSET S] == IF SS = {} THEN <<>> ELSE LET ss == CHOOSE ss \in SS : TRUE IN Append(MakeSeq[SS \ {ss}], ss) IN SortSeq(MakeSeq[S], <) IN FastSort({3, 1, 2})) = (<<1, 2, 3>>)
\* book: §11.1.2 p175
ASSUME (LET IsDirectedGraph(G) == G = [node |-> G.node, edge |-> G.edge] /\ G.edge \subseteq (G.node \X G.node) IN <<IsDirectedGraph([node |-> {1, 2}, edge |-> {<<1, 2>>}]), IsDirectedGraph([node |-> {1}, edge |-> {<<1, 2>>}]), IsDirectedGraph([node |-> {1}, edge |-> {}, x |-> 1])>>) = (<<TRUE, FALSE, FALSE>>)
\* book: §11.1.4 p182
ASSUME (Tail("abc")) = ("bc")
ASSUME ("abc" \o "de") = ("abcde")
ASSUME (LET L & M == {s \o t : s \in L, t \in M} IN {"one", "two"} & {"s"}) = ({"ones", "twos"})
\* book: §11.1.4 p184
ASSUME (LET tok(s) == {<<s>>} IN tok("==")) = ({<<"==">>})
ASSUME (LET Tok(S) == {<<s>> : s \in S} IN Tok({"+", "-"})) = ({<<"+">>, <<"-">>})
====
