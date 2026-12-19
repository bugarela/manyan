---- MODULE except_at_primed_forms_tlc ----
\* As TLC without -strict: @ is f[d]'s value in the current state, so each
\* @' is that value (tlaplus#1521).
VARIABLES x, ok
Index(b) == IF b THEN 2 ELSE 1
WithArg(v) == [<<v>> EXCEPT ![1] = @']
Init == x = FALSE /\ ok = TRUE
Next ==
    /\ x' = ~x
    /\ ok' = /\ [<<x>> EXCEPT ![1] = @'] = <<x'>>
             /\ [<<x>> EXCEPT ![1] = LET a == @ IN a'] = <<x'>>
             /\ [<<x>> EXCEPT ![1] = UNCHANGED @] = <<UNCHANGED x>>
             /\ [<<FALSE, TRUE>> EXCEPT ![Index(x)] = @'] = [<<FALSE, TRUE>> EXCEPT ![Index(x)] = x']
             /\ [<<x>> EXCEPT ![1] = ~@, ![1] = @'] = <<~x'>>
             /\ [<<<<x>>>> EXCEPT ![1] = [@ EXCEPT ![1] = @']] = <<<<x'>>>>
             /\ [<<1>> EXCEPT ![1] = [<<x>> EXCEPT ![@] = @']] = <<<<x'>>>>
             /\ [[a |-> <<x>>] EXCEPT !.a[1] = @'] = [a |-> <<x'>>]
             /\ WithArg(x) = <<x'>>
             /\ [<<x>> EXCEPT ![1] = @]' = <<x'>>
             /\ ENABLED (x' = ~x /\ [<<x>> EXCEPT ![1] = @'] = <<~x>>)
Ok == ok
====
INIT Init
NEXT Next
INVARIANT Ok
