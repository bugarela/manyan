import Ref.Spec.FlatCheck
import Ref.Spec.Decide

/-!
# A substitution of the configuration, as a constant

`N <- D` in a configuration has `ref` check the module with `N` defined
as `D` is (`substDefs`). Where `D` is a constant, of the fragment with
no module and mentioning nothing the module or the configuration binds,
that is the module with the constant `N` of `D`'s value: what TLC checks.
`substConsts?` finds those values; `scopeOf_substConsts` proves that the
definitions with `N == D` among them, and those without but `N` the
value, mean alike.
-/

namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U}

omit M in
/-- The value of `d`, a constant of the fragment with no module, where
`ref` finds the same one in a state and in a state primed. -/
def constVal? (d : Expr) : Option Val :=
  if core? (kindsOf []) [] [] d then
    match (world .exec {}).ev .empty [] d, (world .exec {}).ev (.mk [] none true) [] d with
    | .ok a, .ok b => match (world .exec {}).eq a b with
      | .ok true => some a
      | _ => none
    | _, _ => none
  else none

universe u in
theorem constVal?_sound {d : Expr} {v : Val} (h : constVal? d = some v) {V : Type u} {M : Model V} (hM : M.Axioms)
    {ι : _root_.String → V} (hι : M.Fresh ι) (m : Moment V) : M.sem [] [] d m = M.ofVal ι v := by
  unfold constVal? at h
  split at h
  · next hc =>
    split at h
    · next a b ea eb =>
      split at h
      · next hab =>
        cases h
        have mo : ModOk (kindsOf []) [] [] [] [] [] := modOk?_sound (by decide)
        have rep : ∀ (σ : St) (m : Moment V) (v : Val), StRep M ι σ m → (world .exec {}).ev σ [] d = .ok v →
            Rep M ι v (M.sem [] [] d m) := fun σ m v hs ev =>
          fragment_rep hM hι mo (fun _ h => by cases h) (fun _ _ _ _ _ h => by simp at h) (w := {})
            (fun _ => rfl) rfl hs (core?_sound hc) ev
        cases hm : m.primed
        · have hs : StRep M ι .empty m := by
            unfold St.empty StRep
            exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h),
              fun _ _ h => (by cases h)⟩
          exact (rep _ m _ hs ea).2.2
        · have hs : StRep M ι (.mk [] none true) m := by
            unfold StRep
            exact ⟨fun _ => rfl, fun _ _ h => (by simp at h), fun h => (by cases h)⟩
          have ra := rep _ { m with primed := false } _ (by
            unfold St.empty StRep
            exact ⟨fun h => (by cases h), fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩) ea
          have rb := rep _ m _ hs eb
          have := (eq_sound hM hι {} _ ra.1 rb.1 ra.2.1 rb.2.1 hab).1 rfl
          rw [rb.2.2, ← this]
      · cases h
    · cases h
  · cases h

/-- Removing the definition `N == d` and binding `N` beneath to what it
meant, where nothing before it mentions it: every name means the same. -/
theorem scopeOf_const {ρ ρ' : Scope U} {A B : List (_root_.String × List _root_.String × Expr)} {N : _root_.String}
    {d : Expr} {μ : Meaning U} (hA : ∀ q ∈ A, ¬ Mentions N q.2.2) (hnA : N ∉ A.map (·.1))
    (hρ : ∀ y, y ≠ N → ρ'.lookup y = ρ.lookup y) (hN : ρ'.lookup N = some μ)
    (hμ : M.meaningOf (M.scopeOf ρ A) N [] d = μ) :
    ∀ y, (M.scopeOf ρ (A ++ (N, [], d) :: B)).lookup y = (M.scopeOf ρ' (A ++ B)).lookup y := by
  have hpre : ∀ y, y ≠ N → (M.scopeOf ρ A).lookup y = (M.scopeOf ρ' A).lookup y := fun y hy =>
    scopeOf_agree_later (· ≠ N) A (fun z hz => (hρ z hz).symm)
      (fun pre q post e z hz => .inl fun hzN => hA q (by rw [e]; simp) (hzN ▸ hz)) y (.inl hy)
  intro y
  rw [scopeOf_append, scopeOf_cons, hμ, scopeOf_append]
  refine scopeOf_agree_later (fun _ => True) B (fun z _ => ?_) (fun _ _ _ _ _ _ => .inl trivial) y (.inl trivial)
  simp only [List.lookup]
  by_cases hz : z = N
  · subst hz; simp only [beq_self_eq_true]; rw [scopeOf_lookup hnA, hN]
  · simp only [beq_false_of_ne hz]; exact hpre z hz

/-- So with the definitions before and after: an operator's recursion,
solvable without `N == d`, is solvable with it. -/
theorem solvable_const {ρ ρ' : Scope U} {A B : List (_root_.String × List _root_.String × Expr)} {N : _root_.String}
    {d : Expr} {μ : Meaning U} (hA : ∀ q ∈ A, ¬ Mentions N q.2.2) (hnA : N ∉ A.map (·.1))
    (hρ : ∀ y, y ≠ N → ρ'.lookup y = ρ.lookup y) (hN : ρ'.lookup N = some μ)
    (hμ : M.meaningOf (M.scopeOf ρ A) N [] d = μ) (hs : M.Solvable ρ' (A ++ B)) :
    M.Solvable ρ (A ++ (N, [], d) :: B) := by
  intro pre x ps e post hsplit hps
  have hfix : ∀ {σ σ' : Scope U}, (∀ y, Mentions y e → σ.lookup y = σ'.lookup y) →
      (∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: σ') e) →
      ∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: σ) e :=
    fun hσ ⟨G, hG⟩ => ⟨G, fun as => (hG as).trans (den_agree e fun y hy => by
      rw [List.lookup_append, List.lookup_append]
      congr 1
      simp only [List.lookup]
      split
      · rfl
      · exact (hσ y hy).symm)⟩
  rcases List.append_eq_append_iff.1 hsplit with ⟨a', hpre, hB⟩ | ⟨c', hA', hpost⟩
  · -- the definition is after `N == d`
    cases a' with
    | nil =>
      simp only [List.append_nil] at hpre
      cases hB; exact absurd rfl hps
    | cons q a'' =>
      cases hB
      subst hpre
      refine hfix (fun y _ => ?_) (hs (A ++ a'') x ps e post (by simp) hps)
      exact scopeOf_const hA hnA hρ hN hμ y
  · -- the definition is before it
    cases c' with
    | nil => cases hpost; exact absurd rfl hps
    | cons q c'' =>
      cases hpost
      subst hA'
      refine hfix (fun y hy => ?_) (hs pre x ps e (c'' ++ B) (by simp) hps)
      have hyN : y ≠ N := fun h => hA (x, ps, e) (by simp) (h ▸ hy)
      exact scopeOf_agree_later (· ≠ N) pre (fun z hz => (hρ z hz).symm)
        (fun pre' q post' e' z hz => .inl fun hzN => hA q (by rw [e']; simp) (hzN ▸ hz)) y (.inl hyN)

omit M in
/-- Each of `Ns` that `D` defines as a constant: its value, and `D`
without it. -/
def substConsts? (Γ : List _root_.String) : List _root_.String → List (_root_.String × List _root_.String × Expr) →
    Option (List (_root_.String × Val) × List (_root_.String × List _root_.String × Expr))
  | [], D => some ([], D)
  | N :: Ns, D => match D.find? (·.1 == N) with
    | some (_, [], d) =>
      if !Γ.contains N && (allNames d).all (bare? D Γ) && laterOk? D && decide (D.map (·.1)).Nodup then
        match constVal? d with
        | some v => (substConsts? (Γ ++ [N]) Ns (D.filter (·.1 != N))).map fun (vs, D') => ((N, v) :: vs, D')
        | none => none
      else none
    | _ => none

theorem constScope_append (ι : _root_.String → U) (Γ Γ' : List (_root_.String × Val)) :
    M.constScope ι (Γ ++ Γ') = M.constScope ι Γ ++ M.constScope ι Γ' := by
  unfold constScope; rw [List.map_append]

universe u in
/-- Where `substConsts?` finds the values `vs`: the definitions `D`, the
constants `Γ`, and those without them, the constants with them, give
each name the same meaning, and the second's recursions solvable, the
first's are. -/
theorem scopeOf_substConsts {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι) :
    ∀ (Ns : List _root_.String) (Γ : List (_root_.String × Val))
    (D : List (_root_.String × List _root_.String × Expr)) {vs D'},
    substConsts? (Γ.map (·.1)) Ns D = some (vs, D') →
    (∀ y, (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup y = (M.scopeOf (M.constScope ι (Γ ++ vs) ++ M.preludeScope) D').lookup y) ∧
    (M.Solvable (M.constScope ι (Γ ++ vs) ++ M.preludeScope) D' → M.Solvable (M.constScope ι Γ ++ M.preludeScope) D)
  | [], Γ, D, vs, D', h => by
    simp only [substConsts?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.append_nil]
    exact ⟨fun _ => rfl, fun h => h⟩
  | N :: Ns, Γ, D, vs, D', h => by
    unfold substConsts? at h
    split at h
    · next x d hf =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨hΓ, hb⟩, hl⟩, hnd⟩ := hc
        split at h
        · next v hv =>
          obtain ⟨⟨vs', D''⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hxN : x = N := by simpa using List.find?_some hf
          subst hxN
          obtain ⟨A, B, hD⟩ := List.append_of_mem (List.mem_of_find?_eq_some hf)
          subst hD
          obtain ⟨hnA, hnB, -⟩ := names_split rfl hnd
          have hfilt : (A ++ (x, [], d) :: B).filter (·.1 != x) = A ++ B := by
            rw [List.filter_append, List.filter_cons]
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
            congr 1 <;> refine List.filter_eq_self.2 fun q hq => ?_ <;> simp only [bne_iff_ne, ne_eq]
            · exact fun e => hnA (List.mem_map.2 ⟨q, hq, e⟩)
            · exact fun e => hnB (List.mem_map.2 ⟨q, hq, e⟩)
          rw [hfilt] at hr
          have hΓ' : (Γ ++ [(x, v)]).map (·.1) = Γ.map (·.1) ++ [x] := by simp
          rw [← hΓ'] at hr
          obtain ⟨ih1, ih2⟩ := scopeOf_substConsts hM hι Ns (Γ ++ [(x, v)]) (A ++ B) hr
          have hA : ∀ q ∈ A, ¬ Mentions x q.2.2 := fun q hq => by
            obtain ⟨A1, A2, e⟩ := List.append_of_mem hq
            exact (laterOk?_sound hl A1 q (A2 ++ (x, [], d) :: B) (by rw [e]; simp)).1 x (by simp)
          have hxΓ : x ∉ Γ.map (·.1) := not_mem_iff_contains.1 hΓ
          have hρ : ∀ y, y ≠ x → (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope).lookup y = (M.constScope ι Γ ++ M.preludeScope).lookup y :=
            fun y hy => by
              rw [constScope_append, List.append_assoc]
              by_cases hyΓ : y ∈ (M.constScope ι Γ).map (·.1)
              · rw [lookup_app_mem hyΓ, lookup_app_mem hyΓ]
              · rw [lookup_app_not hyΓ, lookup_app_not hyΓ, lookup_app_not (by simp [constScope]; exact hy)]
          have hcm : (M.constScope ι Γ).map (·.1) = Γ.map (·.1) := by simp [constScope]
          have hN : (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope).lookup x = some (.exp fun _ => M.ofVal ι v) := by
            rw [constScope_append, List.append_assoc, lookup_app_not (by rw [hcm]; exact hxΓ)]
            simp [constScope]
          have hμ : M.meaningOf (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) A) x [] d = .exp fun _ => M.ofVal ι v := by
            unfold meaningOf
            simp only [List.isEmpty_nil, if_true, Meaning.exp.injEq]
            have he : M.den (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) A) d = M.sem [] [] d := by
              unfold sem
              refine den_agree d fun y hy => ?_
              have hby := hb y (mentions_allNames hy)
              simp only [bare?, Bool.and_eq_true, Bool.not_eq_true'] at hby
              replace hby := And.intro (not_mem_iff_contains.1 hby.1) (not_mem_iff_contains.1 hby.2)
              have hyA : y ∉ A.map (·.1) := fun h => hby.1 (by simp only [List.map_append, List.mem_append]; exact .inl h)
              rw [scopeOf_lookup hyA, lookup_app_not (by rw [hcm]; exact hby.2)]
              rfl
            rw [he]
            funext m
            exact constVal?_sound hv hM hι m
          refine ⟨fun y => (scopeOf_const hA hnA hρ hN hμ y).trans (by rw [ih1 y, List.append_assoc]; rfl),
            fun hs => solvable_const hA hnA hρ hN hμ (ih2 (by rw [List.append_assoc]; exact hs))⟩
        · cases h
      · cases h
    · cases h

end Ref.Spec.Model
