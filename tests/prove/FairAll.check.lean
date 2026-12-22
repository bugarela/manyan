
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `Procs = {1, 2}`, evaluating 12 deep. -/
namespace FairAll
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- premises
-- world vs_Procs = [.int 1, .int 2]
#guard /- h_v_Procs -/ Premise.gives ((toLtlWorld [("Procs", .set [.int 1, .int 2])] 12 none none).ev .empty [] (.name "Procs"))
  [.int 1, .int 2]
-- end premises
-- not at depth 0; and of values not canonical, `vs` is not as given
#guard !Premise.gives ((toLtlWorld [("Procs", .set [.int 1, .int 2])] 0 none none).ev .empty [] (.name "Procs")) [.int 1, .int 2]
#guard Premise.gives ((toLtlWorld [("Procs", .set [.int 2, .int 1])] 12 none none).ev .empty [] (.name "Procs")) [.int 1, .int 2]
end FairAll
