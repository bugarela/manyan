import Ref.Spec.InstParams

/-!
# Operator constants substituted

What `ref`'s flattening defines for an operator constant `Op(_)` that an
instance substitutes (`instanceDefs`): `I!$Op(#p0, …) == LET q0 == #p0 IN
… e` for `Op <- LAMBDA q0, … : e`, and `I!$Op(#p0, …) == F(LET #z == #p0
IN #z, …)` for `Op <- F`. An operator constant takes values: passed an
operator, it reads `default` (`Model.argMeaning`), as the `LET`s make it.
Each definition means what `argMeaning` gives the substitution
(`lambdaEntry_meaning`, `nameEntry_meaning`).
-/

namespace Ref.Spec.Model
open Ref
variable {U : Type _} {M : Model U}

omit M in
/-- `letsOf`, unfolded from the outermost `LET`. -/
def letsR : List (_root_.String × _root_.String) → Expr → Expr
  | [], b => b
  | (q, p) :: l, b => .letIn q [] (.name p) (letsR l b)

omit M in
theorem letsR_concat : ∀ (l : List (_root_.String × _root_.String)) (x : _root_.String × _root_.String) (b : Expr),
    letsR (l ++ [x]) b = letsR l (.letIn x.1 [] (.name x.2) b)
  | [], _, _ => rfl
  | (q, p) :: l, x, b => by simp only [List.cons_append, letsR, letsR_concat l x b]

omit M in
theorem letsOf_eq : ∀ (l : List (_root_.String × _root_.String)) (b : Expr), letsOf l b = letsR l.reverse b
  | [], _ => rfl
  | x :: l, b => by
    unfold letsOf at *
    rw [List.foldl_cons, List.reverse_cons, letsR_concat]
    exact letsOf_eq l _

theorem den_letIn_nil (ρ : Scope U) (x : _root_.String) (d b : Expr) :
    M.den ρ (.letIn x [] d b) = M.den ((x, .exp (M.den ρ d)) :: ρ) b := by
  rw [den]; simp only [List.isEmpty_nil, ite_true]

/-- Under the `LET`s, each `q` is bound to what its `p` means outside them. -/
theorem den_letsR (σ : Scope U) (b : Expr) : ∀ (L : List (_root_.String × _root_.String)) (l : Scope U),
    (∀ qp ∈ L, qp.2 ∉ l.map (·.1) ∧ qp.2 ∉ L.map (·.1)) →
    M.den (l ++ σ) (letsR L b) = M.den ((L.map fun qp => (qp.1, Meaning.exp (M.den σ (.name qp.2)))).reverse ++ l ++ σ) b
  | [], l, _ => by simp [letsR]
  | (q, p) :: L, l, h => by
    have hp := h (q, p) (.head _)
    have hv : M.den (l ++ σ) (.name p) = M.den σ (.name p) := by
      rw [den, den, lookup_app_not hp.1]
    rw [letsR, den_letIn_nil, hv]
    have ih := den_letsR σ b L ((q, .exp (M.den σ (.name p))) :: l) fun qp hq => by
      have h1 := h qp (.tail _ hq)
      refine ⟨fun hm => ?_, fun hm => h1.2 (List.mem_cons_of_mem _ hm)⟩
      rcases List.mem_cons.1 hm with he | hm
      · exact h1.2 (by simp [he])
      · exact h1.1 hm
    rw [List.cons_append] at ih
    rw [ih]
    simp [List.append_assoc]

variable (M) in
/-- How `bindParams` binds one argument. -/
def argBind : Arg U → Meaning U
  | .exp e => .exp e
  | .op f => .op fun bs => f (bs.map (Arg.toExp M))

variable (M) in
/-- The arguments `as` padded to `k` with `default`. -/
def padded (k : _root_.Nat) (as : List (Arg U)) : List (Arg U) :=
  as ++ List.replicate (k - as.length) (Arg.exp fun _ => M.default)

theorem bindParams_eq (ps : List _root_.String) (as : List (Arg U)) :
    M.bindParams ps as = ps.zip ((M.padded ps.length as).map M.argBind) := by
  unfold bindParams padded argBind; rfl

theorem length_padded (k : _root_.Nat) (as : List (Arg U)) : k ≤ (M.padded k as).length := by
  unfold padded; simp; omega

omit M in
theorem lookup_zip_get {α} : ∀ {ps : List _root_.String} {l : List α} (i : _root_.Nat) (hi : i < ps.length)
    (hl : i < l.length), ps.Nodup → (ps.zip l).lookup ps[i] = some l[i]
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | p :: ps, a :: l, 0, _, _, _ => by simp [List.lookup]
  | p :: ps, a :: l, i + 1, hi, hl, hnd => by
    have hi' : i < ps.length := by simpa using hi
    have hl' : i < l.length := by simpa using hl
    have hne : (ps[i] == p) = false := beq_false_of_ne fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem _)
    show List.lookup ps[i] ((p, a) :: ps.zip l) = some l[i]
    rw [List.lookup, hne]
    exact lookup_zip_get i hi' hl' (List.nodup_cons.1 hnd).2

/-- A parameter, read: its argument's value, `default` where it is an
operator or missing. -/
theorem den_param {ρ : Scope U} {ps : List _root_.String} {as : List (Arg U)} (hnd : ps.Nodup)
    (i : _root_.Nat) (hi : i < ps.length) :
    M.den (M.bindParams ps as ++ ρ) (.name ps[i]) =
      Arg.toExp M ((M.padded ps.length as)[i]'(Nat.lt_of_lt_of_le hi (length_padded _ _))) := by
  have hl : i < ((M.padded ps.length as).map M.argBind).length := by
    simpa using Nat.lt_of_lt_of_le hi (length_padded (M := M) ps.length as)
  have hk : ps[i] ∈ (M.bindParams ps as).map (·.1) := by rw [bindParams_keys]; exact List.getElem_mem _
  rw [den, lookup_app_mem hk, bindParams_eq, lookup_zip_get i hi hl hnd]
  simp only [List.getElem_map]
  generalize (M.padded ps.length as)[i]'(Nat.lt_of_lt_of_le hi (length_padded _ _)) = a
  cases a <;> rfl

/-- Parameters `qs` bound to the values of parameters `ps` (as many) read
in `σ`: `qs` bound to the arguments' values. -/
theorem bindParams_norm {ρ : Scope U} {qs ps : List _root_.String} (as : List (Arg U))
    (hlen : ps.length = qs.length) (hnd : ps.Nodup) :
    qs.zip (ps.map fun p => Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name p))) =
      M.bindParams qs ((as.map (Arg.toExp M)).map .exp) := by
  rw [bindParams_eq qs]
  apply List.ext_getElem
  · have := length_padded (M := M) qs.length ((as.map (Arg.toExp M)).map .exp)
    simp at this ⊢; omega
  · intro i h1 h2
    have hq : i < qs.length := by simp at h1; omega
    have hp : i < ps.length := by omega
    simp only [List.getElem_zip, List.getElem_map]
    congr 1
    rw [den_param hnd i hp]
    unfold padded
    by_cases ha : i < as.length
    · rw [List.getElem_append_left (by simpa using ha), List.getElem_append_left (by simpa using ha)]
      simp [argBind]
    · rw [List.getElem_append_right (by simpa using ha), List.getElem_append_right (by simpa using ha)]
      simp [argBind, Arg.toExp]

/-- `Op <- LAMBDA qs : b`, flattened. -/
theorem lambdaEntry_meaning {ρ : Scope U} {qs ps : List _root_.String} {b : Expr}
    (hlen : ps.length = qs.length) (hq : qs ≠ []) (hnd : ps.Nodup) (hps : ∀ p ∈ ps, p ∉ qs)
    (hb : ∀ z, Mentions z b → z ∉ ps) :
    M.plainMeaning ρ ps (letsOf (qs.zip ps) b) = M.argMeaning ρ (.lambda qs b) := by
  have hp : ps ≠ [] := fun e => hq (List.eq_nil_of_length_eq_zero (by rw [← hlen, e]; rfl))
  unfold plainMeaning argMeaning
  simp only [List.isEmpty_iff, hp, ite_false, denArgs]
  congr 1; funext as
  rw [letsOf_eq]
  have := den_letsR (M := M) (M.bindParams ps as ++ ρ) b (qs.zip ps).reverse [] fun qp hm => by
    refine ⟨by simp, fun hk => ?_⟩
    have h2 : qp.2 ∈ ps := (List.of_mem_zip (List.mem_reverse.1 hm)).2
    rw [List.map_reverse, List.map_fst_zip (by omega), List.mem_reverse] at hk
    exact hps _ h2 hk
  rw [List.nil_append] at this
  rw [this, List.append_nil, List.map_reverse, List.reverse_reverse]
  have hz : (qs.zip ps).map (fun qp => (qp.1, Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name qp.2)))) =
      qs.zip (ps.map fun p => Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name p))) := by
    rw [List.zip_map_right]; rfl
  rw [hz, bindParams_norm as hlen hnd]
  refine den_agree b fun z hz' => ?_
  by_cases hk : z ∈ (M.bindParams qs ((as.map (Arg.toExp M)).map .exp)).map (·.1)
  · rw [lookup_app_mem hk, lookup_app_mem hk]
  · rw [lookup_app_not hk, lookup_app_not hk, lookup_app_not (by rw [bindParams_keys]; exact hb z hz')]

/-- `Op <- F`, `F` a definition of `k` parameters, flattened. -/
theorem nameEntry_meaning {ρ σ : Scope U} {y : _root_.String} {ps qs : List _root_.String} {d : Expr}
    (hlen : qs.length = ps.length) (hp : ps ≠ []) (hnd : ps.Nodup) (hy : y ∉ ps)
    (hl : ρ.lookup y = some (.op fun bs => M.den (M.bindParams qs bs ++ σ) d)) :
    M.plainMeaning ρ ps (.op y (ps.map fun p => .letIn "#z" [] (.name p) (.name "#z"))) = M.argMeaning ρ (.name y) := by
  unfold plainMeaning argMeaning
  simp only [List.isEmpty_iff, hp, ite_false, denArgs, hl]
  congr 1; funext as
  have hy' : y ∉ (M.bindParams ps as).map (·.1) := by rw [bindParams_keys]; exact hy
  rw [den, lookup_app_not hy', hl]
  dsimp only
  -- the arguments: each `LET #z == p IN #z`, the value of `p`
  have hargs : ∀ l : List _root_.String, M.denArgs (M.bindParams ps as ++ ρ)
      (l.map fun p => .letIn "#z" [] (.name p) (.name "#z")) =
      l.map fun p => Arg.exp (M.den (M.bindParams ps as ++ ρ) (.name p)) := by
    intro l
    induction l with
    | nil => rw [List.map_nil, denArgs]; rfl
    | cons p l ih =>
      simp only [List.map_cons, denArgs, ih, den_letIn_nil]
      congr 2
  have hX : M.bindParams qs (ps.map fun p => Arg.exp (M.den (M.bindParams ps as ++ ρ) (.name p))) =
      qs.zip (ps.map fun p => Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name p))) := by
    rw [bindParams_eq]; unfold padded; simp [hlen]; rfl
  simp only [hargs, hX, bindParams_norm as hlen.symm hnd]
