---- MODULE assert_error_location ----
\* AssertError compares the message of TLC's exception, which names where
\* the error was when it names an expression; a function over tuples of
\* names is TLC's error on a tuple of another length, though its body
\* reads no part; TLCFP is TLC's synchronized tlcFingerprint (TLC 1.8.0 at
\* 5e4bb0c, ValueSemanticsAssume's AssertError assumptions).
EXTENDS Naturals, Sequences, TLC, TLCExt
Subset == Seq({}) \subseteq Seq({})
Short == DOMAIN [<<a, b>> \in {<<1>>} |-> 42]
Long == DOMAIN [<<a, b>> \in {<<1, 2, 3>>}, c \in {4} |-> 42]
FP == TLCFP({<<a, b>> \in ({1} \X {2} \X {3}) : TRUE})
ASSUME PrintT(AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\nline 8, col 11 to line 8, col 35 of module assert_error_location", Subset))
ASSUME PrintT(AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.", Subset))
ASSUME PrintT(AssertError("In applying the function\n[<<a, b>> \\in {<<1>>} |-> <expression 42>],\nthe first argument is:\n<<1>>\nwhich does not match its formal parameter.\n", Short))
ASSUME PrintT(AssertError("Attempted to apply the operator overridden by the Java method\npublic static synchronized tlc2.value.impl.IntValue tlc2.module.TLCExt.tlcFingerprint(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.", FP))
ASSUME PrintT(Long)
====
CHECK_DEADLOCK FALSE
