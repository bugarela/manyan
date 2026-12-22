
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `t = 1`, `u = 2`, evaluating 12 deep. -/
namespace FairOneBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- premises
-- world v0 = (.int 1)
-- world v1 = (.int 2)
-- world vs_Few = [.int 2]
-- world vs_LitAt1 = [.int 2]
-- world vs_StrAt1 = [.str "b"]
#guard /- h_v_Few -/ Premise.gives ((toLtlWorld [("t", (.int 1)), ("u", (.int 2))] 12 none none).ev .empty [] (.name "Few"))
  [.int 2]
#guard /- h_ok -/ modOk? fragKinds [("t", (.int 1)), ("u", (.int 2))] (timeless temporals D) ["done", "n"] [] []
#guard /- h_ev_Few -/ Premise.gives ((tie Oracle.exec (modWorld [("t", (.int 1)), ("u", (.int 2))] (timeless temporals D) ["done", "n"]) 12).ev (.mk [] none true) [] (.name "Few"))
  [.int 2]
#guard /- h_v_LitAt1 -/ Premise.gives ((toLtlWorld [("t", (.int 1)), ("u", (.int 2))] 12 none none).ev .empty [] (.op "{}" [.int 2]))
  [.int 2]
#guard /- h_set_LitAt1 -/ setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "{}" [.int 2])
#guard /- h_ev_LitAt1 -/ Premise.gives ((tie Oracle.exec (modWorld [("t", (.int 1)), ("u", (.int 2))] (timeless temporals D) ["done", "n"]) 12).ev (.mk [] none true) [] (.op "{}" [.int 2]))
  [.int 2]
#guard /- h_v_StrAt1 -/ Premise.gives ((toLtlWorld [("t", (.int 1)), ("u", (.int 2))] 12 none none).ev .empty [] (.op "{}" [.str "b"]))
  [.str "b"]
#guard /- h_set_StrAt1 -/ setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "{}" [.str "b"])
#guard /- h_ev_StrAt1 -/ Premise.gives ((tie Oracle.exec (modWorld [("t", (.int 1)), ("u", (.int 2))] (timeless temporals D) ["done", "n"]) 12).ev (.mk [] none true) [] (.op "{}" [.str "b"]))
  [.str "b"]
-- end premises
end FairOneBad
