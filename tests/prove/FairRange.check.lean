
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `N = 2`, evaluating 12 deep. -/
namespace FairRange
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- premises
-- world k_N = (2 : _root_.Int)
#guard /- h_v_Procs -/ Premise.gives ((toLtlWorld [("N", .int (2 : _root_.Int))] 12 none none).ev .empty [] (.name "Procs"))
  ((List.range ((2 : _root_.Int) - (1) + 1).toNat).map fun (i : _root_.Nat) => Val.int ((1) + i))
-- end premises
-- at a depth of 3 or more, of at most 100000 numbers
#guard !Premise.gives ((toLtlWorld [("N", .int 2)] 2 none none).ev .empty [] (.name "Procs")) [.int 1, .int 2]
#guard Premise.gives ((toLtlWorld [("N", .int 2)] 3 none none).ev .empty [] (.name "Procs")) [.int 1, .int 2]
#guard (match (toLtlWorld [("N", .int 100001)] 9 none none).ev .empty [] (.name "Procs") with | .ok _ => false | .error _ => true)
end FairRange
