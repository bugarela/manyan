---- MODULE compare_overridden_order ----
\* Sorting a set of Nat and a union TLC cannot enumerate: TLC compares the
\* second element written with the first, so the error is the one of the
\* value compared from (ValueSemanticsCases' NatPairCupZero, TLC 1.8.0 at
\* 5e4bb0c).
EXTENDS Naturals, FiniteSets, TLC, TLCExt
ASSUME PrintT(AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to enumerate S \\cup T when S:\n{0}\nand T:\nNat\nare not both enumerable", Cardinality({Nat, Nat \cup {0}})))
ASSUME PrintT(AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to compare overridden value Nat with non-overridden value:\n({0}) \\cup Nat", Cardinality({Nat \cup {0}, Nat})))
====
CHECK_DEADLOCK FALSE
