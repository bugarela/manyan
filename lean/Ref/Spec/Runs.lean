import Ref.Spec.Den

/-!
# Runs of definitions

Facts of `runsBy` and `runFold` (`Den.lean`): units relabelled run alike
(`runFold_map`), and units none of which mentions a definition after it
run one by one (`runsBy_flat`).
-/

namespace Ref.Spec
namespace Model
variable {U : Type u} (M : Model U)

omit M in
theorem cutBy_map {τ τ' : Type v} {d : τ → List _root_.String} {d' : τ' → List _root_.String}
    {m : _root_.String → τ → Prop} {m' : _root_.String → τ' → Prop} (f : τ → τ')
    (hd : ∀ u, d' (f u) = d u) (hm : ∀ y u, m' y (f u) = m y u) (g post : List τ) :
    cutBy d' m' (g.map f) (post.map f) = cutBy d m g post := by
  unfold cutBy
  have hp : ∀ k, (∀ u ∈ g.map f ++ (post.map f).take k, ∀ y ∈ ((post.map f).drop k).flatMap d', ¬ m' y u) =
      (∀ u ∈ g ++ post.take k, ∀ y ∈ (post.drop k).flatMap d, ¬ m y u) := fun k => by
    rw [← List.map_take, ← List.map_drop, ← List.map_append, List.flatMap_map]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hd, hm]
  simp only [List.length_map]
  congr 2
  funext k
  rw [hp k]

omit M in
theorem runsBy_map {τ τ' : Type v} {d : τ → List _root_.String} {d' : τ' → List _root_.String}
    {m : _root_.String → τ → Prop} {m' : _root_.String → τ' → Prop} (f : τ → τ')
    (hd : ∀ u, d' (f u) = d u) (hm : ∀ y u, m' y (f u) = m y u) :
    ∀ l : List τ, runsBy d' m' (l.map f) = (runsBy d m l).map (·.map f)
  | [] => by simp [runsBy]
  | u :: post => by
    have hc := cutBy_map f hd hm [u] post
    rw [List.map_singleton] at hc
    rw [List.map_cons, runsBy, runsBy, hc, ← List.map_take, ← List.map_drop, runsBy_map f hd hm (post.drop _)]
    simp
termination_by l => l.length
decreasing_by simp; omega

omit M in
theorem ite_pos {P : Prop} (h : P) {α : Sort _} {a b : α} : @ite α P (Classical.propDecidable P) a b = a := by
  simp [h]

omit M in
theorem ite_neg {P : Prop} (h : ¬ P) {α : Sort _} {a b : α} : @ite α P (Classical.propDecidable P) a b = b := by
  simp [h]

omit M in
theorem zipWith_snd {α β : Type _} {γ : Type _} {a : α → γ} : ∀ (A : List α) (K : List β), A.length = K.length →
    (A.zipWith (fun e p => (a e, p)) K).map (·.2) = K
  | [], [], _ => rfl
  | _ :: A, _ :: K, h => by simp only [List.zipWith_cons_cons, List.map_cons, zipWith_snd A K (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

omit M in
theorem readOffAt_length (G : _root_.Nat × List (Arg U) × Moment U → U) :
    ∀ i (ks : List (_root_.String × Bool)), (readOffAt G i ks).length = ks.length
  | _, [] => rfl
  | i, _ :: ks => by simp [readOffAt, readOffAt_length G (i + 1) ks]

theorem knot_length (mean : Scope U → Scope U) : (M.knot mean).length = (mean []).length := by
  simp [knot, readOff, readOffAt_length, knotKinds]

/-- What a run defines, as names and meanings, depends only on its units'
names and meanings. -/
theorem runFold_map {τ τ' : Type v} {d : τ → List _root_.String} {d' : τ' → List _root_.String}
    {m : _root_.String → τ → Prop} {m' : _root_.String → τ' → Prop} (f : τ → τ')
    (hd : ∀ u, d' (f u) = d u) (hm : ∀ y u, m' y (f u) = m y u)
    {E : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)}
    {E' : List _root_.String → Scope U → τ' → List (Bool × _root_.String × Meaning U)}
    (hE : ∀ s s' ρ u, (E' s ρ (f u)).map (·.2) = (E s' ρ u).map (·.2))
    (s0 s0' : List _root_.String) (base : Scope U) (l : List τ) :
    (M.runFold d' m' E' s0' base (l.map f)).map (·.2) = (M.runFold d m E s0 base l).map (·.2) := by
  unfold runFold
  rw [runsBy_map f hd hm]
  generalize runsBy d m l = rs
  -- each run's meanings, by its units', the names before it aside
  have hmean : ∀ (g : List τ) (o o' : List (Bool × _root_.String × Meaning U)), o'.map (·.2) = o.map (·.2) →
      ∀ ρr (a a' : List (Bool × _root_.String × Meaning U)), a'.map (·.2) = a.map (·.2) →
      ((g.map f).foldl (fun acc u =>
          E' (acc.map (·.2.1) ++ o'.map (·.2.1) ++ s0') (ρr ++ acc.map (·.2) ++ o'.map (·.2) ++ base) u ++ acc) a').map (·.2) =
        (g.foldl (fun acc u =>
          E (acc.map (·.2.1) ++ o.map (·.2.1) ++ s0) (ρr ++ acc.map (·.2) ++ o.map (·.2) ++ base) u ++ acc) a).map (·.2) := by
    intro g o o' ho ρr
    induction g with
    | nil => intro a a' h; exact h
    | cons u g ih =>
      intro a a' h
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      rw [List.map_append, List.map_append, h, ho, hE]
  have hcond : ∀ g : List τ, (∃ u ∈ g.map f, ∃ y ∈ (g.map f).flatMap d', m' y u) = (∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u) :=
    fun g => by
      simp only [List.flatMap_map, hd]
      apply propext
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, y, hy, h⟩; exact ⟨a, ha, y, hy, hm y a ▸ h⟩
      · rintro ⟨a, ha, y, hy, h⟩; exact ⟨f a, ⟨a, ha, rfl⟩, y, hy, (hm y a).symm ▸ h⟩
  suffices key : ∀ (rs : List (List τ)) (o o' : List (Bool × _root_.String × Meaning U)), o'.map (·.2) = o.map (·.2) →
      ((rs.map (·.map f)).foldl (M.runStep d' m' E' s0' base) o').map (·.2) =
        (rs.foldl (M.runStep d m E s0 base) o).map (·.2) from key rs [] [] rfl
  intro rs
  induction rs with
  | nil => intro o o' h; exact h
  | cons g rs ih =>
    intro o o' ho
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    unfold runStep
    rw [List.map_append, List.map_append, hcond g]
    refine congr (congrArg HAppend.hAppend ?_) ho
    have hk : (fun ρr => ((g.map f).foldl (fun acc u =>
          E' (acc.map (·.2.1) ++ o'.map (·.2.1) ++ s0') (ρr ++ acc.map (·.2) ++ o'.map (·.2) ++ base) u ++ acc) []).map (·.2)) =
        fun ρr => (g.foldl (fun acc u =>
          E (acc.map (·.2.1) ++ o.map (·.2.1) ++ s0) (ρr ++ acc.map (·.2) ++ o.map (·.2) ++ base) u ++ acc) []).map (·.2) :=
      funext fun ρr => hmean g o o' ho ρr [] [] rfl
    by_cases hc : ∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u
    · rw [ite_pos hc, ite_pos hc,
        zipWith_snd _ _ (by rw [knot_length, List.length_map]), zipWith_snd _ _ (by rw [knot_length, List.length_map]), hk]
    · rw [ite_neg hc, ite_neg hc]
      exact hmean g o o' ho [] [] [] rfl

omit M in
/-- Units none of which mentions a definition after it run one by one. -/
theorem runsBy_flat {τ : Type v} {d : τ → List _root_.String} {m : _root_.String → τ → Prop} :
    ∀ l : List τ, (∀ pre u post, l = pre ++ u :: post → ∀ y ∈ post.flatMap d, ¬ m y u) →
      runsBy d m l = l.map ([·])
  | [] , _ => by simp [runsBy]
  | u :: post, h => by
    have h0 : cutBy d m [u] post = 0 := by
      have hp := h [] u post rfl
      unfold cutBy
      rw [List.range_succ_eq_map, List.find?_cons]
      split
      · rfl
      · rename_i hf
        exact absurd (@of_decide_eq_false _ (Classical.propDecidable _) hf) (by simpa using hp)
    rw [runsBy, h0, List.take_zero, List.drop_zero,
      runsBy_flat post fun pre u' post' e => h (u :: pre) u' post' (by rw [e]; rfl)]
    rfl

/-- Of definitions none of which reads their own names, `knotFn` is
their meanings' values. -/
theorem knotFn_const {mean : Scope U → Scope U} (hc : ∀ G, mean (readOff (knotKinds mean) G) = mean []) :
    M.knotFn mean = fun a => (((mean [])[a.1]?).map (·.2.at a.2)).getD M.default := by
  have hb : M.knotBody mean = fun _ a => (((mean [])[a.1]?).map (·.2.at a.2)).getD M.default :=
    funext fun G => funext fun a => by simp only [knotBody, hc]
  unfold knotFn
  rw [hb]
  split
  · next h => exact funext (Classical.choose_spec h)
  · next h => exact absurd ⟨_, fun a => rfl⟩ h

end Model
end Ref.Spec
