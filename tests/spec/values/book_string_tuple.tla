---- MODULE book_string_tuple ----
\* options: -strict
\* semantics: a string is a sequence (16.1.10), so it differs from a function whose domain is not 1..Len, a record too, where TLC fails
\* Whether "a" equals <<"a">> TLA+ leaves open: TLC's error.
EXTENDS TLC
ASSUME PrintT(<<"a" = <<>>, "" = <<1, 2>>, <<1>> = "ab", "a" = [x \in {2} |-> "a"]>>)
ASSUME PrintT(<<{"a", <<>>}, "a" \in {<<>>}, <<>> \in {"a", "b"}>>)
ASSUME PrintT(<<"a" = [a |-> 1, b |-> 2], [a |-> 1] = "", {"", [a |-> 1, b |-> 2]}>>)
ASSUME PrintT("a" = <<"a">>)
====
