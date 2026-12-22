---- MODULE Send ----
\* open:
\* A constant message Msg is sent, of any constants the ASSUME holds of:
\* WF1, and <Thm>_spec for any value the checker's context gives them.
EXTENDS TLAPS
CONSTANTS Msg, Other
ASSUME Msg \in STRING
VARIABLES sent, box
vars == <<sent, box>>
Init == sent = "no" /\ box = Other
Send == sent = "no" /\ sent' = "yes" /\ box' = Msg
Spec == Init /\ [][Send]_vars /\ WF_vars(Send)
Waiting == sent = "no"
Sent == sent = "yes" /\ box = Msg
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
