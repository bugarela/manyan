
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `N = 2`, evaluating 12 deep. -/
namespace FairRangeBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
#guard /- h_v_Procs -/ Premise.gives ((toLtlWorld [("N", .int (2 : _root_.Int))] 12 none none).ev .empty [] (.name "Procs"))
  ((List.range ((2 : _root_.Int) - (1) + 1).toNat).map fun (i : _root_.Nat) => Val.int ((1) + i))
end FairRangeBad
