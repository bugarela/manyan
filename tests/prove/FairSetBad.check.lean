
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `Procs = {1, 2}`, evaluating 12 deep. -/
namespace FairSetBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- premises
-- world v0 = (.set [.int 1, .int 2])
-- world vs_CupAll = [.int 0, .int 1, .int 2]
-- world vs_CrossAll = [.fcn [(.int 1, .int 1), (.int 2, .int 1)], .fcn [(.int 1, .int 1), (.int 2, .int 2)], .fcn [(.int 1, .int 2), (.int 2, .int 1)], .fcn [(.int 1, .int 2), (.int 2, .int 2)]]
-- world vs_SubAll = [.set [], .set [.int 1], .set [.int 1, .int 2], .set [.int 2]]
-- world vs_FiltAll = [.int 1, .int 2]
-- world vs_MapAll = [.fcn [(.int 1, .int 1)], .fcn [(.int 1, .int 2)]]
#guard /- h_v_CupAll -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2]))] 12 none none).ev .empty [] (.name "CupAll"))
  [.int 0, .int 1, .int 2]
#guard /- h_ok -/ modOk? fragKinds [("Procs", (.set [.int 1, .int 2]))] (timeless temporals D) ["done"] ["CrossAll", "SubAll"] []
#guard /- h_ev_CupAll -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2]))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.name "CupAll"))
  [.int 0, .int 1, .int 2]
#guard /- h_v_CrossAll -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2]))] 12 none none).ev .empty [] (.name "CrossAll"))
  [.fcn [(.int 1, .int 1), (.int 2, .int 1)], .fcn [(.int 1, .int 1), (.int 2, .int 2)], .fcn [(.int 1, .int 2), (.int 2, .int 1)], .fcn [(.int 1, .int 2), (.int 2, .int 2)]]
#guard /- h_ev_CrossAll -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2]))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.name "CrossAll"))
  [.fcn [(.int 1, .int 1), (.int 2, .int 1)], .fcn [(.int 1, .int 1), (.int 2, .int 2)], .fcn [(.int 1, .int 2), (.int 2, .int 1)], .fcn [(.int 1, .int 2), (.int 2, .int 2)]]
#guard /- h_v_SubAll -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2]))] 12 none none).ev .empty [] (.name "SubAll"))
  [.set [], .set [.int 1], .set [.int 1, .int 2], .set [.int 2]]
#guard /- h_ev_SubAll -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2]))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.name "SubAll"))
  [.set [], .set [.int 1], .set [.int 1, .int 2], .set [.int 2]]
#guard /- h_v_FiltAll -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2]))] 12 none none).ev .empty [] (.name "FiltAll"))
  [.int 1, .int 2]
#guard /- h_ev_FiltAll -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2]))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.name "FiltAll"))
  [.int 1, .int 2]
#guard /- h_v_MapAll -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2]))] 12 none none).ev .empty [] (.name "MapAll"))
  [.fcn [(.int 1, .int 1)], .fcn [(.int 1, .int 2)]]
#guard /- h_ev_MapAll -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2]))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.name "MapAll"))
  [.fcn [(.int 1, .int 1)], .fcn [(.int 1, .int 2)]]
-- end premises
end FairSetBad
