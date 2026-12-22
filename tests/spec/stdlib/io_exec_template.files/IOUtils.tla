---- MODULE IOUtils ----
\* The operators of CommunityModules' IOUtils that the test uses, with its
\* definitions: TLC replaces them by its Java, as Manyan by its own.
LOCAL INSTANCE Integers
IOExecTemplate(commandTemplate, parameters) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
IOEnvExecTemplate(env, commandTemplate, parameters) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
====
