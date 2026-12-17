---- MODULE book_cdot_any_state ----
\* options: -Dtlc2.tool.impl.Tool.cdot=true
\* book: §16.2.3 p.313 "<<s,t>>[[A \cdot B]] == \E state u : <<s,u>>[[A]] /\
\* <<u,t>>[[B]]"; §14.2.6 p.240 — expected No error: u ranges over all
\* states, its y free in A6 and set by B's frame in A5.
EXTENDS Naturals
VARIABLES x, y
v == <<x, y>>
Spec == x \in 0..1 /\ y \in 0..1 /\ [][x' \in 0..1 /\ y' \in 0..1]_v
A5 == [][ ((x' = 1 - x /\ y' = y) \cdot (x' = 1 - x /\ y' = y)) <=> UNCHANGED v ]_v
A6 == [][ (x' = x + 1 /\ y' \in 0..1) \cdot (y' = y /\ x' \in 0..1) ]_v
====
SPECIFICATION Spec
PROPERTIES A5 A6
