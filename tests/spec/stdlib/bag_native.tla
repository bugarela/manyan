---- MODULE bag_native ----
\* options: -strict
\* semantics: Bags defines BagIn(e, B) as e \in DOMAIN B, so BagIn(2, 2 :> -1) is TRUE (TLC: FALSE)
\* bag_native_tlc's values but BagIn's; the others TLA+ defines as TLC
\* has them, or leaves open.
EXTENDS Integers, Bags, TLC
ASSUME PrintT(<<IsABag(<<"a">>), IsABag(3), IsABag({}), IsABag(<<>>), IsABag([a |-> 1])>>)
ASSUME PrintT(<<CopiesIn(2, 2 :> -1), BagIn(2, 2 :> -1), BagToSet(<<2, 2>>), SetToBag({3, 1, 2})>>)
ASSUME PrintT(<<BagUnion({3}), BagUnion({<<1, 2>>, 2 :> 3}), (1 :> 2 @@ 2 :> 1) (-) (1 :> 1 @@ 3 :> 4)>>)
====
