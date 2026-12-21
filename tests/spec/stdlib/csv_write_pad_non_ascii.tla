\* CSVWrite pads to a width in characters, as Java's String.format: "é"
\* is one, though two bytes in UTF-8.
\* options: -allow-io
---- MODULE csv_write_pad_non_ascii ----
EXTENDS Sequences, TLC, CSV, IOUtils
F == "csv_write_pad_non_ascii.csv"
ASSUME CSVWrite("%1$5s|%2$-5s|", <<"é", "e">>, F)
ASSUME IOExec(<<"cat", F>>).stdout = "  \"é\"|\"e\"  |\n"
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
