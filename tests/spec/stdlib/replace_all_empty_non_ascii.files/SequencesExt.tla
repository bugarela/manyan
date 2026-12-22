---- MODULE SequencesExt ----
\* TLC replaces ReplaceAllSubSeqs of strings by its Java, as Manyan by its
\* own; CommunityModules' definition takes a string's characters apart,
\* as only the Java does.
ReplaceAllSubSeqs(r, s, t) == CHOOSE x \in {} : TRUE
====
