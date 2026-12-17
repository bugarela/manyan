\* book: §16.1.10 p.308 — expected: rejected; "a \ character can appear in a string expression only as
\* the first character of" \" \\ \t \n \f \r (SANY, Manyan reject; ref reads "\q" as "q")
---- MODULE SsStringEscape ----
VARIABLE x
Init == x = "\q"
Next == x' = x
====
