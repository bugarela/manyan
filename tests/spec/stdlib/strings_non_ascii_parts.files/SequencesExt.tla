---- MODULE SequencesExt ----
\* CommunityModules' definitions the test uses: TLC replaces
\* LongestCommonPrefix by its Java, as Manyan by its own.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences
IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(s, 1, Len(s)) = SubSeq(t, 1, Len(s))
Prefixes(s) == { SubSeq(s, 1, l) : l \in 0..Len(s) }
CommonPrefixes(S) ==
  LET P == UNION { Prefixes(seq) : seq \in S }
  IN { prefix \in P : \A t \in S: IsPrefix(prefix, t) }
LongestCommonPrefix(S) ==
  CHOOSE longest \in CommonPrefixes(S): \A other \in CommonPrefixes(S): Len(other) <= Len(longest)
====
