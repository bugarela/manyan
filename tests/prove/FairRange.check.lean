
/-! `<Thm>_spec`'s premise `h_v_Procs` can hold: at a depth of 3 or more,
of a range of at most 100000 numbers. -/
namespace FairRange
open Manyanlib.Ref
def procs (n : Nat) (k : Int) : Option (List Int) :=
  match (toLtlWorld [("N", .int k)] n none none).ev .empty [] (.name "Procs") with
  | .ok (.set w) => some (w.map fun | .int i => i | _ => -1)
  | _ => none
#guard procs 3 2 == some [1, 2]
#guard procs 9 2 == some [1, 2]
#guard procs 2 2 == none
#guard procs 9 0 == some []
#guard (procs 9 100000).map (·.length) == some 100000
#guard procs 9 100001 == none
end FairRange
