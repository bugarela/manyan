import Lean
import Manyanlib.Ref.Spec.Arith

/-! # `tla_arith`: `tla`'s goals of integers and logic

Integers of `Int`, `Nat` and `a..b` become Lean's, and `+`, `-`, `*`, `\div`,
`%`, the orders and `IF` theirs, each by a fact of the model's axioms;
`omega` then closes. -/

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
/-- Takes apart each hypothesis that is an `∧` or an `∃`, and then an `∨`,
of those no more than five in a case: 32 goals at most. -/
elab "tla_cases" : tactic => do
  let rec go (g : MVarId) (fuel ors : Nat) : MetaM (List MVarId) := g.withContext do
    let fuel + 1 := fuel | return [g]
    let mut or? := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← whnfR (← instantiateMVars d.type)
      if t.isAppOf ``And || t.isAppOf ``Exists then
        let gs ← g.cases d.fvarId
        return (← gs.toList.mapM fun s => go s.mvarId fuel ors).flatten
      if t.isAppOf ``Or && or?.isNone then or? := some d.fvarId
    let (some v, n + 1) := (or?, ors) | return [g]
    let gs ← g.cases v
    return (← gs.toList.mapM fun s => go s.mvarId fuel n).flatten
  liftMetaTactic fun g => go g 64 5

open Lean Elab Tactic in
/-- `tla_bounded n t`: `t` within `n` thousand heartbeats. Running out, of
those or of depth, is a failure `first` goes on from, not an error of the
file: `withoutRecover`, or `all_goals` would log it and admit the goal. -/
elab "tla_bounded " n:num t:tacticSeq : tactic => do
  let s ← saveState
  tryCatchRuntimeEx
    (withoutRecover <| withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := n.getNat * 1000 }) <| evalTactic t)
    fun _ => do s.restore; throwError "tla_bounded: out of heartbeats or depth"

/-- `tla_ints h`: hypotheses and goals rewritten with each other, integer
terms as Lean's. `decide` settles the `0 < b` of `\div` and `%` for a
literal `b`; another divisor stays. -/
syntax "tla_ints " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla_ints $h) => `(tactic|
    simp_all (config := { decide := true }) only [cond_ite, holds_not, holds_conj, holds_disj, holds_eq,
      addint_ofInt $h, subint_ofInt $h, multint_ofInt $h, div_ofInt $h, mod_ofInt $h, ofInt_eq_iff $h,
      holds_leq_ofInt $h, exists_eq_left', exists_and_left])

/-- `tla_arith h`: integers of `Int`, `Nat` and `a..b` as Lean's, and `omega`. -/
syntax "tla_arith " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla_arith $h) => `(tactic| tla_bounded 200000 (
    simp (config := { failIfUnchanged := false }) only [holds_mem_intvl $h, mem_Int_iff $h, mem_Nat_iff $h,
      Model.less, holds_imp, holds_conj, holds_disj, holds_iff, holds_eq, holds_not, holds_bAll, holds_bEx,
      holds_All, holds_Ex] at *
    all_goals intros
    all_goals try and_intros
    all_goals tla_cases
    all_goals try tla_ints $h
    all_goals repeat' split
    all_goals try tla_ints $h
    all_goals try and_intros
    all_goals (first | trivial | omega | exact ⟨_, rfl, by omega⟩ | exact ⟨_, rfl⟩ | grind)))

end Manyanlib.Ref.Spec
