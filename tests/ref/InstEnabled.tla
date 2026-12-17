---- MODULE InstEnabled ----
\* ENABLED in an instance binds the instance's variables primed in its
\* module's text, definitions expanded (Specifying Systems 17.5.5, 17.8):
\* there x' and y' are apart, though x and y both stand for z.
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
K == INSTANCE InstEnabledP WITH a <- z
Init == z = 0
Next == UNCHANGED z
Spec == Init /\ [][Next]_z
E == I!E
EU == I!EU
EA == I!EA
Nested == K!E2
\* I!Try == LAMBDA A(_) : ENABLED A(z): the prime of an action passed in
\* is not the module's, so z' = 5 /\ z' = 6, FALSE (TLC says TRUE)
F(w) == z' = 5 /\ w' = 6
Try == ~I!Try(F)
\* written here, ENABLED substitutes plainly: z' = 5 /\ z' = 6 is FALSE
Direct == ENABLED F(z)
Outer == ~ENABLED I!Act
\* an argument written in the module is expanded into ENABLED: x' apart
\* from y' in both (I!C of 17.8, which TLC finds FALSE)
EP == I!EP
ES == I!ES
\* WF of an action always enabled (x' and y' apart) and never taken
Fair == I!Fair
====
