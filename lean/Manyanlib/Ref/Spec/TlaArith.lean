import Lean
import Manyanlib.Ref.Spec.Arith

/-! # `tla_arith`: `tla`'s goals of integers and logic

Integers of `Int`, `Nat` and `a..b` become Lean's, `+`, `-`, `*`, `=<` and
`IF` theirs, each by a fact of the model's axioms; `omega` then closes. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

theorem ofInt_eq_iff (h : M.Axioms) {a b : _root_.Int} : M.ofInt a = M.ofInt b ↔ a = b :=
  ⟨ofInt_inj h, congrArg _⟩

theorem mem_Int_iff (h : M.Axioms) {k : U} : M.holds (M.mem k M.Int) ↔ ∃ z, k = M.ofInt z :=
  ⟨Int_ofInt h, fun ⟨z, e⟩ => e ▸ ofInt_mem_Int h z⟩

theorem mem_Nat_iff (h : M.Axioms) {k : U} : M.holds (M.mem k M.Nat) ↔ ∃ z, k = M.ofInt z ∧ 0 ≤ z :=
  ⟨fun hk => let ⟨z, e⟩ := Int_ofInt h (Nat_sub_Int h hk); ⟨z, e, (ofInt_mem_Nat h).1 (e ▸ hk)⟩,
    fun ⟨_, e, hz⟩ => e ▸ (ofInt_mem_Nat h).2 hz⟩

open Classical in
theorem cond_ite (A t e : U) : M.cond A t e = if M.holds A then t else e := by
  split
  · exact cond_pos (by assumption) t e
  · exact cond_neg (by assumption) t e

end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref.Spec
open Manyanlib.Ref.Spec.Model

open Lean Elab Tactic Meta in
/-- Takes apart each hypothesis that is an `∧`, an `∨` or an `∃`. -/
elab "tla_cases" : tactic => do
  let rec go (g : MVarId) (fuel : Nat) : MetaM (List MVarId) := g.withContext do
    let fuel + 1 := fuel | return [g]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← whnfR (← instantiateMVars d.type)
      if t.isAppOf ``And || t.isAppOf ``Or || t.isAppOf ``Exists then
        let gs ← g.cases d.fvarId
        return (← gs.toList.mapM fun s => go s.mvarId fuel).flatten
    return [g]
  liftMetaTactic fun g => go g 64

/-- `tla_arith h`: integers of `Int`, `Nat` and `a..b` as Lean's, and `omega`. -/
syntax "tla_arith " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla_arith $h) => `(tactic| (
    simp (config := { failIfUnchanged := false }) only [holds_mem_intvl $h, mem_Int_iff $h, mem_Nat_iff $h, holds_imp,
      holds_conj, holds_disj, holds_eq, holds_not] at *
    intros
    tla_cases
    all_goals simp_all only [cond_ite, holds_not, holds_eq, addint_ofInt $h, subint_ofInt $h, multint_ofInt $h,
      ofInt_eq_iff $h, holds_leq_ofInt $h]
    all_goals repeat' split
    all_goals try simp_all only [addint_ofInt $h, subint_ofInt $h, multint_ofInt $h, ofInt_eq_iff $h,
      holds_leq_ofInt $h, exists_eq_left', exists_and_left]
    all_goals (first | trivial | omega | grind)))

end Manyanlib.Ref.Spec
