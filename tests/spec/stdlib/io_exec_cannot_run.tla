\* options: -allow-io
\* IOExec of a program that cannot be started is TLC's error, Java's
\* "Cannot run program", not a run that exited 127 (Specular D-34).
---- MODULE io_exec_cannot_run ----
EXTENDS IOUtils, TLC, Integers
ASSUME IOExec(<<"./no-such-program-io-exec">>).exitValue # 0
====
