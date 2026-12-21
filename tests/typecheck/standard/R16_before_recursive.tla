\* covers: R16
---- MODULE R16_before_recursive ----
\* @type: Str => Str;
RECURSIVE F(_)
F(n) == IF n = 1 THEN 1 ELSE F(n)
====
