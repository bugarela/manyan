\* covers: R18
---- MODULE R18_alias_in_let ----
\* @type: $entry;
P == LET \* @typeAlias: entry = Int;
         a == 1 IN a
====
