/- Runs `While.check` on each `M.tla M.cfg` pair, until it is wired into
`manyan-sem` (the meanings in `Manyanlib/Ref/Open.lean` await approval).
`lake env lean --run tests/ref/open/Run.lean M.tla M.cfg ...`; the
expected output of the three cases is `expected.out`. -/
import Manyanlib.Ref.OpenCheck
import Manyanlib.Load
import Manyanlib.Check
open Manyanlib.Ref

partial def arrow (c : Ctx) (ρ : Env) : Expr → Option (Env × Expr × Expr)
  | .op "-+->" [f, g] => some (ρ, f, g)
  | .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => arrow c ρ' d
    | _ => none
  | _ => none

def one (mPath cPath : String) : IO Unit := do
  let mText ← IO.FS.readFile mPath
  let (m, own) ← match parseModules mText with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => throw (IO.userError "no module")
    | .error why => throw (IO.userError why)
  let mods ← Manyanlib.modulesIn [(System.FilePath.mk mPath).parent.getD "."] m own
  let cText ← IO.FS.readFile cPath
  let cfg ← match parseConfig cText with
    | .ok c => pure c
    | .error w => throw (IO.userError w)
  let r : M (List String) := do
    let (m, cfg) ← Manyanlib.checked mods m cfg
    let md ← mkModel m cfg none
    md.properties.mapM fun (x, e) => do
      let some (ρ, f, g) := arrow md.c [] e | pure s!"property {x} not -+->"
      pure <| match While.check md ρ f g with
        | .ok .holds => s!"property {x} holds"
        | .ok (.violated _ _ k) => s!"property {x} violated after {k}"
        | .error (.undef w) => s!"property {x} undefined: {w}"
        | .error (.unknown w) => s!"property {x} unknown: {w}"
        | .error (.undefBool w) => s!"property {x} undefined: {w}"
  match r with
  | .ok l => for s in l do IO.println s
  | .error (.undef w) => IO.println s!"undefined: {w}"
  | .error (.unknown w) => IO.println s!"unknown: {w}"
  | .error (.undefBool w) => IO.println s!"undefined: {w}"

def main (args : List String) : IO Unit := do
  let mut l := args
  while l.length ≥ 2 do
    IO.println s!"== {l[1]!}"
    one l[0]! l[1]!
    l := l.drop 2
