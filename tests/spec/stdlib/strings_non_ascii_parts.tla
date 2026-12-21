\* LongestCommonPrefix and ReplaceAllSubSeqs of strings work on characters,
\* as TLC's UTF-16 units: "é" and "è" share no prefix, though their UTF-8
\* bytes share the first.
---- MODULE strings_non_ascii_parts ----
EXTENDS Sequences, SequencesExt
VARIABLE names
Init == names = {"é"}
Next == names' = {"é", "è"}
Shared == LongestCommonPrefix(names) # ""
ASSUME LongestCommonPrefix({"éa", "éb"}) = "é"
ASSUME ReplaceAllSubSeqs("-", "", "éè") = "-é-è"
====
INIT Init
NEXT Next
INVARIANT Shared
