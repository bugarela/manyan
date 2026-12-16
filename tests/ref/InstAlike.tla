---- MODULE InstAlike ----
\* vars is the module's, which InstAlikeN gives again, written alike:
\* InstAlikeN's own definitions mean the same by either.
VARIABLE x
vars == << x >>
INSTANCE InstAlikeN
Zero == vars = << 0 >>
====
