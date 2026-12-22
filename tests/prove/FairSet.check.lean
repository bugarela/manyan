
/-! `<Thm>_spec`'s premises can hold together, so the theorem says
something: of one `Γ`, one depth and one `vs`. -/
namespace FairSet
open Manyanlib.Ref
/-- A value of the sets here, written out. -/
partial def sh : Val → String
  | .int i => toString i
  | .set l => "{" ++ ",".intercalate (l.map sh) ++ "}"
  | .fcn g => "<<" ++ ",".intercalate (g.map (sh ·.2)) ++ ">>"
  | _ => "?"
def holds (n : Nat) (s : String) (size : Nat) : Bool :=
  let Γ := [("Procs", Val.set [.int 1, .int 2])]
  let D' := Spec.Model.timeless temporals D
  match (toLtlWorld Γ n none none).ev .empty [] (.name s),
      (tie Oracle.exec (Spec.Model.modWorld Γ D' ["done"]) n).ev (.mk [] none true) [] (.name s) with
  | .ok (.set v), .ok (.set w) =>
    -- one `vs` for both premises
    Spec.Model.modOk? fragKinds Γ D' ["done"] ["CrossAll", "SubAll"] [] && sh (.set v) == sh (.set w) && v.length == size
  | _, _ => false
#guard holds 12 "CupAll" 3
#guard holds 12 "CrossAll" 4
#guard holds 12 "SubAll" 4
#guard holds 12 "FiltAll" 2
#guard holds 12 "MapAll" 2
#guard !holds 0 "CupAll" 3
end FairSet
