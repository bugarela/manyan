---- MODULE spec_is_constant ----
\* A specification that is a constant is its value, which TLC rejects,
\* TRUE as well as FALSE.
VARIABLE x
Spec == TRUE
====
SPECIFICATION Spec
