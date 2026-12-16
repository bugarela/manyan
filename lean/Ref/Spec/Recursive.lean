import Ref.Spec.Den

/-!
# Recursive operators

What `opOf` gives a recursive definition where expanding it a finite
number of times computes a value (`fixedAt`): that value, which every
operator satisfying the definition has too, and the definition holds
there (`opOf_fixed`).
-/

namespace Ref.Spec
universe u
namespace Model
variable {U : Type u} {T : (List (Arg U) → Exp U) → List (Arg U) → Exp U}

/-- What `n + 1` expansions fix, each operator with the values of `n`
has. -/
theorem fixedAt_spec {n : _root_.Nat} {as : List (Arg U)} {v : Exp U} (h : fixedAt T (n + 1) as = some v)
    (G : List (Arg U) → Exp U) (hG : ∀ bs w, fixedAt T n bs = some w → G bs = w) : T G as = v := by
  unfold fixedAt at h
  split at h
  · next hex => cases h; exact Classical.choose_spec hex G hG
  · cases h

/-- A value fixed stays fixed with one more expansion. -/
theorem fixedAt_succ : ∀ {n : _root_.Nat} {as : List (Arg U)} {v : Exp U},
    fixedAt T n as = some v → fixedAt T (n + 1) as = some v
  | 0, _, _, h => by simp [fixedAt] at h
  | n + 1, as, v, h => by
    have low : ∀ G : List (Arg U) → Exp U, (∀ bs w, fixedAt T (n + 1) bs = some w → G bs = w) →
        ∀ bs w, fixedAt T n bs = some w → G bs = w := fun G hG bs w hw => hG bs w (fixedAt_succ hw)
    have hex : ∃ v', ∀ G : List (Arg U) → Exp U, (∀ bs w, fixedAt T (n + 1) bs = some w → G bs = w) → T G as = v' :=
      ⟨v, fun G hG => fixedAt_spec h G (low G hG)⟩
    have e : fixedAt T (n + 1 + 1) as = some (Classical.choose hex) := by
      unfold fixedAt; rw [dif_pos hex]; rfl
    rw [e]
    let G₀ : List (Arg U) → Exp U := fun bs => (fixedAt T (n + 1) bs).getD v
    have hG₀ : ∀ bs w, fixedAt T (n + 1) bs = some w → G₀ bs = w := fun bs w hw => by simp [G₀, hw]
    rw [← Classical.choose_spec hex G₀ hG₀, fixedAt_spec h G₀ (low G₀ hG₀)]

theorem fixedAt_le {m n : _root_.Nat} (hmn : m ≤ n) {as : List (Arg U)} {v : Exp U}
    (h : fixedAt T m as = some v) : fixedAt T n as = some v := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact fixedAt_succ ih

/-- Expansions fix one value at most. -/
theorem fixedAt_eq {m n : _root_.Nat} {as : List (Arg U)} {v v' : Exp U}
    (h : fixedAt T m as = some v) (h' : fixedAt T n as = some v') : v = v' := by
  have := (fixedAt_le (Nat.le_max_left m n) h).symm.trans (fixedAt_le (Nat.le_max_right m n) h')
  exact Option.some.inj this

/-- Each operator that satisfies the definition has the values its
expansions fix. -/
theorem solution_fixed {G : List (Arg U) → Exp U} (hG : ∀ as, G as = T G as) :
    ∀ {n : _root_.Nat} {as : List (Arg U)} {v : Exp U}, fixedAt T n as = some v → G as = v
  | 0, _, _, h => by simp [fixedAt] at h
  | _ + 1, as, _, h => (hG as).trans (fixedAt_spec h G fun _ _ hw => solution_fixed hG hw)

variable (M : Model U)

/-- Where expanding `x(ps) == d` a finite number of times computes a
value, the operator `opOf` gives has it, and satisfies the definition
there. -/
theorem opOf_fixed {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} {n : _root_.Nat}
    {as : List (Arg U)} {v : Exp U}
    (h : fixedAt (fun G as => M.den (M.bindParams ps as ++ (x, .op G) :: ρ) d) n as = some v) :
    M.opOf ρ x ps d as = v ∧ M.den (M.bindParams ps as ++ (x, .op (M.opOf ρ x ps d)) :: ρ) d = v := by
  have val : ∀ {n bs w}, fixedAt (fun G as => M.den (M.bindParams ps as ++ (x, .op G) :: ρ) d) n bs = some w →
      M.opOf ρ x ps d bs = w := fun {n bs w} hw => by
    unfold opOf
    split
    · next hs => exact solution_fixed (Classical.choose_spec hs) hw
    · have hex : ∃ n v, fixedAt (fun G as => M.den (M.bindParams ps as ++ (x, .op G) :: ρ) d) n bs = some v :=
        ⟨n, w, hw⟩
      unfold fixedOp; rw [dif_pos hex]
      exact fixedAt_eq (Classical.choose_spec (Classical.choose_spec hex)) hw
  refine ⟨val h, ?_⟩
  cases n with
  | zero => simp [fixedAt] at h
  | succ n => exact fixedAt_spec h _ fun _ _ hw => val hw

end Model
end Ref.Spec
