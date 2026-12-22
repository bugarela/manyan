
/-! `<Thm>_spec`'s premise `h_v_Procs` can hold, so the theorem says
something: of a set in canonical order, at any depth above 0. -/
namespace FairAll
open Manyanlib.Ref
def procs (n : Nat) (vs : List Val) : Option (List Int) :=
  match (toLtlWorld [("Procs", .set vs)] n none none).ev .empty [] (.name "Procs") with
  | .ok (.set w) => some (w.map fun | .int i => i | _ => -1)
  | _ => none
#guard procs 1 [.int 1, .int 2] == some [1, 2]
#guard procs 9 [.int 1, .int 2] == some [1, 2]
#guard procs 0 [.int 1, .int 2] == none
-- not canonical: ref gives the set back in another order, the premise fails
#guard procs 9 [.int 2, .int 1] == some [1, 2]
end FairAll
