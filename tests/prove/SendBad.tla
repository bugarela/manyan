---- MODULE SendBad ----
\* open: Live_11 Live_12
\* What is sent is Msg, not Other, which the ASSUME does not say differs:
\* the steps that sending gives Sent are left open.
EXTENDS TLAPS
CONSTANTS Msg, Other
ASSUME Msg \in STRING
VARIABLES sent, box
vars == <<sent, box>>
Init == sent = "no" /\ box = Other
Send == sent = "no" /\ sent' = "yes" /\ box' = Msg
Spec == Init /\ [][Send]_vars /\ WF_vars(Send)
Waiting == sent = "no"
Sent == sent = "yes" /\ box = Other
THEOREM Live == Spec => (Waiting ~> Sent)
<1>1. Waiting /\ [Send]_vars => Waiting' \/ Sent'
  BY DEF Waiting, Sent, Send, vars
<1>2. Waiting /\ <<Send /\ Send>>_vars => Sent'
  BY DEF Waiting, Sent, Send, vars
<1>3. Waiting => ENABLED <<Send>>_vars
  BY DEF Waiting, Send, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
====
