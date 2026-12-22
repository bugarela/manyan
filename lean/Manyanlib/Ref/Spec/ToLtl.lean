import Manyanlib.Ref.Spec.Laws
import Manyanlib.Ref.Spec.Liveness

/-! # What `toLtl` writes is what the prover states

The prover's liveness theorems are of `Ltl.Sat` of `ltlBox`, `ltlLeadsTo`,
`ltlWF` and `ltlSF` (`Spec/Liveness.lean`). Here the checker's `toLtl`,
of the TLA⁺ formula each stands for, is proved to write a formula that
holds of the same behaviors, so no theorem rests on a copy by hand.

`Writes c r ρ e H`: the formula `toLtl` writes of `e` (of `~e`), its
atoms read by `r`, holds of the behaviors where `H` does (does not).
It composes: `writes_atom`, `writes_box`, `writes_leadsTo`, `writes_wf`,
`writes_sf`, then `writes_and`, `writes_imp` and `writes_name`.

An atom is a `leaf`: a part of constant level `toLtl` folds to its value,
any other it keeps, with `ρ`. `Reads c r ρ e A` says `A` agrees with both:
with the value in every state where `e` is folded, else with `r`'s reading. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} (M : Model U) (c : Ctx) (r : Expr × Env → Exp U) (ρ : Env)

/-- `A` is what `toLtl`'s atom of `e` means, folded or not. -/
def Reads (e : Expr) (A : Exp U) : Prop :=
  (∀ g, constBool c ρ e = some g → ∀ m, M.holds (A m) ↔ g = true) ∧ (constBool c ρ e = none → r (e, ρ) = A)

/-- What `toLtl` writes of `e` (of `~e`, if not `pos`) holds where `H` does
(does not). -/
def Writes (e : Expr) (H : (_root_.Nat → _root_.String → U) → Prop) : Prop :=
  ∀ pos d f, toLtl c ρ pos e d = .ok f → ∀ b, f.Sat (fun a => stepI M (r a)) b ↔ (H b ↔ pos = true)

variable {M c r ρ}

theorem reads_of_atom {e : Expr} {A : Exp U} (hf : constBool c ρ e = none) (hr : r (e, ρ) = A) :
    M.Reads c r ρ e A :=
  ⟨fun _ h => (Option.some_ne_none _ (h ▸ hf)).elim, fun _ => hr⟩

theorem leaf_reads {e : Expr} {A : Exp U} (h : M.Reads c r ρ e A) (pos : Bool) (b : _root_.Nat → _root_.String → U) :
    (leaf c ρ pos e).Sat (fun a => stepI M (r a)) b ↔ (Ltl.atom A pos).Sat (stepI M) b := by
  unfold leaf
  cases hg : constBool c ρ e with
  | some g =>
    have := h.1 g hg ⟨b 0, b 1, false⟩
    cases g <;> cases pos <;> simp_all [Ltl.Sat, stepI]
  | none => simp only [Ltl.Sat, stepI, h.2 hg]

theorem toLtl_leaf {e : Expr} (ht : temporal c ρ 64 e = false) (pos : Bool) (d : _root_.Nat) :
    toLtl c ρ pos e d = .ok (leaf c ρ pos e) := by
  unfold toLtl; simp [ht, pure, Except.pure]

/-- `toLtl` of a temporal formula is not too deep where it answers. -/
theorem toLtl_depth {e : Expr} {pos : Bool} {d : _root_.Nat} {f : Formula} (ht : temporal c ρ 64 e = true)
    (h : toLtl c ρ pos e d = .ok f) : ¬ d > 1000 := fun hd => by
  unfold toLtl at h
  simp [ht, hd, unknown, throw, throwThe, MonadExceptOf.throw] at h

/-- A part not temporal: `e` of the first step. -/
theorem writes_atom {e : Expr} {A : Exp U} (ht : temporal c ρ 64 e = false) (h : M.Reads c r ρ e A) :
    M.Writes c r ρ e ((Ltl.atom A true).Sat (stepI M)) := by
  intro pos d f hf b
  rw [toLtl_leaf ht] at hf; cases hf
  rw [leaf_reads h]
  cases pos <;> simp [Ltl.Sat, stepI]

/-- `[]x`, `x` not temporal: `ltlBox`. -/
theorem writes_box {x : Expr} {P : Exp U} (ht : temporal c ρ 64 x = false) (h : M.Reads c r ρ x P) :
    M.Writes c r ρ (.op "[]" [x]) ((ltlBox P).Sat (stepI M)) := by
  intro pos d f hf b
  have hT : temporal c ρ 64 (.op "[]" [x]) = true := temporal_op _ (by decide)
  have hd := toLtl_depth hT hf
  unfold toLtl at hf
  simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, toLtl_leaf ht] at hf
  cases hf
  cases pos <;>
    simp only [ltlBox, Ltl.Sat, leaf_reads h, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI]

/-- `p ~> q`, neither temporal: `ltlLeadsTo`. -/
theorem writes_leadsTo {p q : Expr} {P Q : Exp U} (hp : temporal c ρ 64 p = false) (hq : temporal c ρ 64 q = false)
    (rp : M.Reads c r ρ p P) (rq : M.Reads c r ρ q Q) :
    M.Writes c r ρ (.op "~>" [p, q]) ((ltlLeadsTo P Q).Sat (stepI M)) := by
  intro pos d f hf b
  have hT : temporal c ρ 64 (.op "~>" [p, q]) = true := temporal_op _ (by decide)
  have hd := toLtl_depth hT hf
  unfold toLtl at hf
  simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, toLtl_leaf hp, toLtl_leaf hq,
    bind, Except.bind, pure, Except.pure] at hf
  cases hf
  cases pos <;>
    simp only [ltlLeadsTo, Ltl.Sat, Ltl.conj_sat, Ltl.disj_sat, leaf_reads rp, leaf_reads rq, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI, Classical.not_forall]

/-- `WF_v(a)`: `ltlWF`. -/
theorem writes_wf {v a : Expr} {A V : Exp U}
    (re : M.Reads c r ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (M.prim "ENABLED" [M.prim "<<A>>_" [A, V]]))
    (ra : M.Reads c r ρ (.op "<<A>>_" [a.unmark, v]) (M.prim "<<A>>_" [A, V])) :
    M.Writes c r ρ (.op "WF_" [v, a]) ((ltlWF M A V).Sat (stepI M)) := by
  intro pos d f hf b
  have hT : temporal c ρ 64 (.op "WF_" [v, a]) = true := temporal_op _ (by decide)
  have hd := toLtl_depth hT hf
  unfold toLtl at hf
  simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, pure, Except.pure] at hf
  cases hf
  cases pos <;>
    simp only [ltlWF, Ltl.Sat, Ltl.conj_sat, Ltl.disj_sat, leaf_reads re, leaf_reads ra, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI, Classical.not_forall]

/-- `SF_v(a)`: `ltlSF`. -/
theorem writes_sf {v a : Expr} {A V : Exp U}
    (re : M.Reads c r ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (M.prim "ENABLED" [M.prim "<<A>>_" [A, V]]))
    (ra : M.Reads c r ρ (.op "<<A>>_" [a.unmark, v]) (M.prim "<<A>>_" [A, V])) :
    M.Writes c r ρ (.op "SF_" [v, a]) ((ltlSF M A V).Sat (stepI M)) := by
  intro pos d f hf b
  have hT : temporal c ρ 64 (.op "SF_" [v, a]) = true := temporal_op _ (by decide)
  have hd := toLtl_depth hT hf
  unfold toLtl at hf
  simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, pure, Except.pure] at hf
  cases hf
  cases pos <;>
    simp only [ltlSF, Ltl.Sat, Ltl.conj_sat, Ltl.disj_sat, leaf_reads re, leaf_reads ra, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI, Classical.not_forall]

theorem writes_and {a g : Expr} {Ha Hg : (_root_.Nat → _root_.String → U) → Prop}
    (ht : temporal c ρ 64 (.op "/\\" [a, g]) = true) (ha : M.Writes c r ρ a Ha) (hg : M.Writes c r ρ g Hg) :
    M.Writes c r ρ (.op "/\\" [a, g]) (fun b => Ha b ∧ Hg b) := by
  intro pos d f hf b
  have hd := toLtl_depth ht hf
  unfold toLtl at hf
  simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false] at hf
  obtain ⟨F, hF, hf⟩ := bind_ok hf
  obtain ⟨G, hG, hf⟩ := bind_ok hf
  cases hf
  have iF := ha _ _ _ hF b
  have iG := hg _ _ _ hG b
  cases pos <;> simp only [Bool.false_eq_true, iff_false, iff_true, ite_false, ite_true] at iF iG ⊢
  · rw [Ltl.disj_sat, iF, iG, Classical.not_and_iff_not_or_not]
  · rw [Ltl.conj_sat, iF, iG]

theorem writes_imp {a g : Expr} {Ha Hg : (_root_.Nat → _root_.String → U) → Prop}
    (ht : temporal c ρ 64 (.op "=>" [a, g]) = true) (ha : M.Writes c r ρ a Ha) (hg : M.Writes c r ρ g Hg) :
    M.Writes c r ρ (.op "=>" [a, g]) (fun b => Ha b → Hg b) := by
  intro pos d f hf b
  have hd := toLtl_depth ht hf
  unfold toLtl at hf
  simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false] at hf
  obtain ⟨F, hF, hf⟩ := bind_ok hf
  obtain ⟨G, hG, hf⟩ := bind_ok hf
  cases hf
  have iF := ha _ _ _ hF b
  have iG := hg _ _ _ hG b
  cases pos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, iff_false, iff_true, ↓reduceIte] at iF iG ⊢
  · rw [Ltl.conj_sat, iF, iG, Classical.not_imp]
  · rw [Ltl.disj_sat, iF, iG]
    by_cases h : Ha b <;> simp [h]

/-- A name of a temporal formula: its definition's. -/
theorem writes_name {x : _root_.String} {d : Expr} {ρ' : Env} {H : (_root_.Nat → _root_.String → U) → Prop}
    (ht : temporal c ρ 64 (.name x) = true)
    (hx : c.lookup ρ x = some (.expr d ρ') ∨ c.lookup ρ x = some (.op [] d ρ')) (h : M.Writes c r ρ' d H) :
    M.Writes c r ρ (.name x) H := by
  intro pos k f hf b
  have hd := toLtl_depth ht hf
  unfold toLtl at hf
  simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false] at hf
  rcases hx with hx | hx <;> rw [hx] at hf <;> exact h _ _ _ hf b

/-- A formula proved of every behavior is one `toLtl`'s holds of. -/
theorem sat_of_writes {e : Expr} {H : (_root_.Nat → _root_.String → U) → Prop} (w : M.Writes c r ρ e H)
    (h : ∀ b, H b) {d : _root_.Nat} {f : Formula} (hf : toLtl c ρ true e d = .ok f) (b : _root_.Nat → _root_.String → U) :
    f.Sat (fun a => stepI M (r a)) b :=
  (w _ _ _ hf b).2 (iff_of_true (h b) rfl)

/-! ## Read in a scope

`r` reads each atom of an expression no instance marks as `den` does in
`Δ`: the prover's `sem` (`fun a => M.den (S M c) a.1`), and the checker's
`atomIn` (`atomIn_reads`). The atoms of `WF_v(a)` and `SF_v(a)` are not
of constant level, so `toLtl` folds neither (`constBool_action`). -/

/-- `ENABLED`, `<<A>>_v` and `[A]_v` no definition names are not folded. -/
theorem constBool_action {o : _root_.String} {args : List Expr} (ho : o ∈ ["ENABLED", "<<A>>_", "[A]_"])
    (hc : c.lookup ρ o = none) : constBool c ρ (.op o args) = none := by
  have hs : (o == "IF" || Ctx.strictOps.contains o) = false := by
    rcases List.mem_cons.1 ho with rfl | ho
    · decide
    rcases List.mem_cons.1 ho with rfl | ho
    · decide
    rcases List.mem_cons.1 ho with rfl | ho
    · decide
    cases ho
  have hl : c.constLevel 100 ρ (.op o args) = false := by
    simp only [Ctx.constLevel, hc, hs, Bool.false_and]
  simp [constBool, hl]

/-- The checker's reading of an atom (`property_holds_model`), of a
formula with no value bound. -/
theorem atomIn_reads {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (e : Expr) (h : ∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) :
    atomIn M ι κ defs [] e = M.sem κ defs e := by
  rw [atomIn_of_none h, semIn_nil]

section
variable {Δ : Scope U} {v a : Expr} (hE : Δ.lookup "ENABLED" = none) (hA : Δ.lookup "<<A>>_" = none)
  (hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → r (e, ρ) = M.den Δ e)
  (ha : a.unmark = a) (hm : enabledMarks (.op "<<A>>_" [a, v]) = none)
  (cE : c.lookup ρ "ENABLED" = none) (cA : c.lookup ρ "<<A>>_" = none)
include hE hA hr hm cE cA

theorem reads_fair :
    M.Reads c r ρ (.op "ENABLED" [.op "<<A>>_" [a, v]])
        (M.prim "ENABLED" [M.prim "<<A>>_" [M.den Δ a, M.den Δ v]]) ∧
      M.Reads c r ρ (.op "<<A>>_" [a, v]) (M.prim "<<A>>_" [M.den Δ a, M.den Δ v]) := by
  refine ⟨reads_of_atom (constBool_action (by decide) cE) ?_, reads_of_atom (constBool_action (by decide) cA) ?_⟩
  · rw [hr _ (fun y h => by cases h; exact hm), den_prim1 hE, den_prim2 hA]
  · rw [hr _ (fun y h => by simp at h), den_prim2 hA]

include ha

theorem writes_wf_den : M.Writes c r ρ (.op "WF_" [v, a]) ((ltlWF M (M.den Δ a) (M.den Δ v)).Sat (stepI M)) :=
  have h := reads_fair hE hA hr hm cE cA
  writes_wf h.1 (by rw [ha]; exact h.2)

theorem writes_sf_den : M.Writes c r ρ (.op "SF_" [v, a]) ((ltlSF M (M.den Δ a) (M.den Δ v)).Sat (stepI M)) :=
  have h := reads_fair hE hA hr hm cE cA
  writes_sf h.1 (by rw [ha]; exact h.2)

end

end Manyanlib.Ref.Spec.Model
