---- MODULE standard_name ----
\* semantics: a module the user supplies with a standard module's name
\* means what it defines: Cardinality({1, 2}) is 42 here. TLC loads its Java
\* operators by the module's name and gives 2 (standard_name_tlc).
\* options: -strict
EXTENDS FiniteSets, TLC
ASSUME PrintT(<<Cardinality({1, 2}), Extra({})>>)
====
