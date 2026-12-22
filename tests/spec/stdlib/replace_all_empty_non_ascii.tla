\* ReplaceAllSubSeqs with an empty pattern puts r before each character
\* of t, a non-ASCII one whole, as TLC's UTF-16 units (Specular CR-6).
---- MODULE replace_all_empty_non_ascii ----
EXTENDS Sequences, SequencesExt
ASSUME ReplaceAllSubSeqs("-", "", "éè") = "-é-è"
ASSUME ReplaceAllSubSeqs("-", "", "aé") = "-a-é"
====
