---- MODULE io_exec_template ----
\* options: -allow-io
\* IOExecTemplate and IOEnvExecTemplate run the command whose words are
\* Java's String.format of each template with the parameters: by index,
\* in turn, padded, cut, in capitals. An action runs one at each step.
\* (Specular D-30: their definitions' CHOOSE stopped the check.)
EXTENDS IOUtils, TLC, Integers
ASSUME PrintT(IOExecTemplate(<<"echo", "%s-%s", "%2$s|%1$-4s|%.2s|%S%%">>, <<"ab", "cd">>))
ASSUME PrintT(IOEnvExecTemplate([V |-> "x y"], <<"sh", "-c", "echo $V %s">>, <<"z">>))
ASSUME PrintT(IOExecTemplate(<<"echo", "none">>, <<>>))
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = IOExecTemplate(<<"sh", "-c", "exit %s">>, <<ToString(x + 1)>>).exitValue
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
