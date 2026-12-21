\* covers: R27
\* semantics: Apalache does not look for a record of Type System 1 inside a record or a variant
---- MODULE R27_old_record_in_record ----
\* @type: { b: [a: Int] };
P == [b |-> [a |-> 1]]
====
