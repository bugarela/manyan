
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `t = 1`, `u = 2`, evaluating 12 deep. -/
namespace FairOneBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
#guard /- h_v_Few -/ Premise.gives ((toLtlWorld [("t", (.int 1)), ("u", (.int 2))] 12 none none).ev .empty [] (.name "Few"))
  [.int 2]
#guard /- h_ok -/ modOk? fragKinds [("t", (.int 1)), ("u", (.int 2))] (timeless temporals D) ["done", "n"] [] []
#guard /- h_ev_Few -/ Premise.gives ((tie Oracle.exec (modWorld [("t", (.int 1)), ("u", (.int 2))] (timeless temporals D) ["done", "n"]) 12).ev (.mk [] none true) [] (.name "Few"))
  [.int 2]
end FairOneBad
