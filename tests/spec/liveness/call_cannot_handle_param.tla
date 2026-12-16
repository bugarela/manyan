---- MODULE call_cannot_handle_param ----
\* TLC expands a call in a property within a try: an error inside, here an
\* operator parameter it cannot take, is a formula it cannot handle at the
\* call, the outermost (Prop), not the parameter.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x
Prop == LET A(P) == <>P IN A(<>[](x = 1))
L == TRUE => Prop
====
SPECIFICATION Spec
PROPERTY L
