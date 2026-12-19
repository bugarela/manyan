---- MODULE book_string_tuple ----
\* options: -strict
\* semantics: a string is a sequence (16.1.10), so it differs from a function on numbers other than 1..Len, where TLC fails
\* Whether "a" equals <<"a">> TLA+ leaves open: TLC's error.
EXTENDS TLC
ASSUME PrintT(<<"a" = <<>>, "" = <<1, 2>>, <<1>> = "ab", "a" = [x \in {2} |-> "a"]>>)
ASSUME PrintT(<<{"a", <<>>}, "a" \in {<<>>}, <<>> \in {"a", "b"}>>)
ASSUME PrintT("a" = <<"a">>)
====
