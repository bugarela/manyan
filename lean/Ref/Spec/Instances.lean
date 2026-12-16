import Ref.Spec.InstanceFlat

/-!
# Flattening a module's instances

A module may have several instances, among its definitions: `ref`'s
flattening keeps its meaning where each instance is as
`flatten_instance` takes it.
-/

namespace Ref.Spec.Model
open Ref
variable {U : Type _} {M : Model U}

/-- What an argument means depends only on the names it mentions. -/
theorem argMeaning_agree {ρ ρ' : Scope U} {e : Expr} (a : Agree ρ ρ' e) : M.argMeaning ρ e = M.argMeaning ρ' e := by
  have h : M.denArgs ρ [e] = M.denArgs ρ' [e] := by
    cases e with
    | lambda ps body =>
      simp only [denArgs]
      congr 2
      funext as
      exact den_agree body fun x hx => by rw [List.lookup_append, List.lookup_append, a x (.lamBody hx)]
    | name g => simp only [denArgs, a g .name, den_agree (.name g) a]
    | _ => simp only [denArgs, den_agree _ a]
  unfold argMeaning
  rw [h, den_agree e a]

/-- What an instance without parameters adds depends only on what its
substitutions mean. -/
theorem instEntries_agree {mods : List Module} {n : _root_.Nat} {i : Instance} {N : Module} {ρ ρ' : Scope U}
    (hp : i.params = []) (h : ∀ c ∈ declared mods n N, M.argMeaning ρ (instEs i c) = M.argMeaning ρ' (instEs i c)) :
    M.instEntries mods n i N ρ = M.instEntries mods n i N ρ' := by
  unfold instEntries
  simp only [hp, withParams, List.isEmpty_nil, ite_true]
  have hσ : (declared mods n N).map (fun c => (c, M.argMeaning ρ ((i.substs.lookup c).getD (.name c)))) =
      (declared mods n N).map (fun c => (c, M.argMeaning ρ' ((i.substs.lookup c).getD (.name c)))) :=
    List.map_congr_left fun c hc => by rw [show (i.substs.lookup c).getD (.name c) = instEs i c from rfl, h c hc]
  rw [hσ]

variable (M) in
/-- The scope after a unit of a module, the draft's: a definition's
meaning, or what an instance adds. -/
noncomputable def unitScope (mods : List Module) (n : _root_.Nat) (D : Scope U) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Scope U
  | .inl (x, ps, d) => (x, M.meaningOf D x ps d) :: D
  | .inr i => match mods.find? (·.name == i.module) with
    | none => D
    | some N => M.instEntries mods n i N D ++ D

omit M in
theorem fold_map {α β γ : Type _} {F : List (α × β) → γ → List (α × β)} {G : List β → γ → List β}
    (E : List β) (hF : ∀ out u, (F out u).map (·.2) ++ E = G (out.map (·.2) ++ E) u) :
    ∀ (l : List γ) out, (l.foldl F out).map (·.2) ++ E = l.foldl G (out.map (·.2) ++ E)
  | [], _ => rfl
  | u :: l, out => by rw [List.foldl_cons, fold_map E hF l, hF, List.foldl_cons]

/-- What a module defines, the draft's, unit by unit. -/
theorem defined_units {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U} :
    (M.defined mods (n + 1) m σ).map (·.2) ++ σ = (units m).foldl (M.unitScope mods n) (M.extOf mods n m σ ++ σ) := by
  rw [defined, List.map_append, List.map_map, List.append_assoc]
  unfold extOf
  have e : ∀ l : Scope U, List.map ((fun x : Bool × _root_.String × Meaning U => x.2) ∘ (true, ·)) l = l := fun l => by
    simp [Function.comp_def]
  rw [e]
  refine fold_map _ (fun out u => ?_) _ []
  match u with
  | .inl (x, ps, d) => simp only [List.map_cons, List.append_assoc, List.cons_append]; rfl
  | .inr i =>
    simp only [unitScope]
    cases hf : mods.find? (·.name == i.module) with
    | none => simp only [hf]
    | some N => simp only [hf, List.map_append, List.map_map, List.append_assoc]; rfl

omit M in
/-- The names an instance's flattening gives its substitutions. -/
def substNames (i : Instance) (n' : Module) : List _root_.String := ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')

variable (M) in
/-- An instance `i` of `N`, `n'` its module flattened, as `inst_base`
takes it, where `ρ` is in scope. -/
structure InstOk (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) (ρ : Scope U) : Prop where
  params : i.params = []
  plain : Plain mods n N
  scope : Scoped mods ((flatPlain mods n N).map (·.1)) n N
  defs : n'.defs = flatPlain mods n N
  decl : ∀ c, c ∈ declared mods n N ↔ c ∈ (n'.vars ++ n'.consts)
  arity : ∀ v ∈ (n'.vars ++ n'.consts), (n'.arities.lookup v).getD 0 = 0
  noLambda : ∀ v ∈ (n'.vars ++ n'.consts), ∀ qs b, instEs i v ≠ .lambda qs b
  noEnabled : ∀ q ∈ n'.defs, q.2.2.enabledActs = []
  declNodup : (n'.vars ++ n'.consts).Nodup
  defsNodup : (n'.defs.map (·.1)).Nodup
  disjoint : ∀ c ∈ (n'.vars ++ n'.consts), c ∉ n'.defs.map (·.1)
  apart : ∀ c ∈ (n'.vars ++ n'.consts), ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x
  kept : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → c ∉ substNames i n' ∧ ρ.lookup c = some (M.argMeaning ρ (instEs i c))
  substs : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ∀ z, Mentions z (instEs i c) → z ∉ substNames i n'
  values : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), M.argMeaning ρ (instEs i c) = .exp (M.den ρ (instEs i c))
  noRec : ∀ q ∈ n'.defs, ¬ Mentions q.1 q.2.2
  later : Later n'.defs
  free : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
    (y ∈ (n'.vars ++ n'.consts) ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1)
  special : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"]
  binders : ∀ q ∈ n'.defs, Untouched (instR i n') q.2.2.binders ∧ Untouched (instR i n') q.2.1 ∧
    ∀ z, Mentions z q.2.2 → instR i n' z = none → ∀ y, instR i n' y ≠ some z

theorem InstOk.base {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {ρ : Scope U}
    (h : M.InstOk mods n i N n' ρ) (y : _root_.String) (hy : y ∉ substNames i n') :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i n')).lookup y :=
  inst_base h.params h.plain h.scope h.defs h.decl h.arity h.noLambda h.noEnabled h.declNodup h.defsNodup h.disjoint
    h.apart h.kept h.substs h.values h.noRec h.later h.free h.special h.binders y hy

variable (M) in
/-- A unit of a module, where `ρ` is in scope, its flattening `ds`, that
mentions no name `bad` holds and makes only such names its own. -/
def UnitOk (mods : List Module) (n : _root_.Nat) (bad : _root_.String → Prop) (ρ : Scope U)
    (ds : List (_root_.String × List _root_.String × Expr)) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Prop
  | .inl q => ds = [q] ∧ ∀ z, Mentions z q.2.2 → ¬ bad z
  | .inr i => (mods.find? (·.name == i.module) = none ∧ ds = []) ∨
      ∃ N n', mods.find? (·.name == i.module) = some N ∧ ds = instanceDefs i n' ∧ M.InstOk mods n i N n' ρ ∧
        (∀ z ∈ substNames i n', bad z) ∧ ∀ c ∈ declared mods n N, ∀ z, Mentions z (instEs i c) → ¬ bad z

/-- Unit by unit, the draft's scope and the flattening's agree but on
`bad` names. -/
theorem units_agree {mods : List Module} {n : _root_.Nat} {bad : _root_.String → Prop}
    (ud : (_root_.String × List _root_.String × Expr) ⊕ Instance → List (_root_.String × List _root_.String × Expr)) :
    ∀ (us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)) (D Fl : Scope U),
      (∀ y, ¬ bad y → D.lookup y = Fl.lookup y) →
      (∀ pre u post, us = pre ++ u :: post → M.UnitOk mods n bad (M.scopeOf Fl (pre.flatMap ud)) (ud u) u) →
      ∀ y, ¬ bad y → (us.foldl (M.unitScope mods n) D).lookup y = (M.scopeOf Fl (us.flatMap ud)).lookup y
  | [], _, _, h, _ => h
  | u :: us, D, Fl, h, hu => by
    rw [List.foldl_cons, List.flatMap_cons, scopeOf_append]
    refine units_agree ud us _ _ ?_ fun pre v post e => ?_
    · have hu0 := hu [] u us rfl
      simp only [List.flatMap_nil] at hu0
      change M.UnitOk mods n bad Fl (ud u) u at hu0
      intro y hy
      match u, hu0 with
      | .inl (x, ps, d), ⟨hd, hm⟩ =>
        rw [hd]
        show (((x, M.meaningOf D x ps d) :: D).lookup y) = ((x, M.meaningOf Fl x ps d) :: Fl).lookup y
        rw [meaningOf_congr fun z hz => h z (hm z hz)]
        simp only [List.lookup]
        split
        · rfl
        · exact h y hy
      | .inr i, .inl ⟨hf, hd⟩ =>
        rw [hd]; simp only [unitScope, hf]; exact h y hy
      | .inr i, .inr ⟨N, n', hf, hd, hok, hsub, hes⟩ =>
        rw [hd]; simp only [unitScope, hf]
        rw [instEntries_agree hok.params fun c hc => argMeaning_agree fun z hz => h z (hes c hc z hz),
          ← hok.base y fun hy' => hy (hsub y hy'), List.lookup_append, List.lookup_append, h y hy]
    · have := hu (u :: pre) v post (by rw [e]; rfl)
      simpa only [List.flatMap_cons, scopeOf_append] using this

omit M in
/-- The definitions an instance adds, flattened: none for a standard module's. -/
def instDefsOf (mods : List Module) (k : _root_.Nat) (i : Instance) : List (_root_.String × List _root_.String × Expr) :=
  match mods.find? (·.name == i.module) with
  | none => []
  | some N => match flattenParts mods N [] k with
    | .ok fN => instanceDefs i (hideLocals fN)
    | .error _ => []

omit M in
theorem forIn_defs' {α ε : Type} {xs : List α} {body : α → Module → Except ε (ForInStep Module)}
    {D : α → List (_root_.String × List _root_.String × Expr)}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → ∃ s', r = .yield s' ∧ s'.defs = s.defs ++ D x) :
    ∀ {s out}, forIn xs s body = .ok out → out.defs = s.defs ++ xs.flatMap D := by
  induction xs with
  | nil => intro s out h; cases h; simp
  | cons x xs ih =>
    intro s out h
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      obtain ⟨s', rfl, hd⟩ := hb x (List.mem_cons_self) s r hx
      rw [ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h, hd, List.flatMap_cons, List.append_assoc]

omit M in
/-- A module that extends only standard modules, flattened: its
instances' definitions, then its own. -/
theorem flatten_units {mods : List Module} {k : _root_.Nat} {m fm : Module}
    (he : ∀ x ∈ m.extends_, mods.find? (·.name == x) = none)
    (hc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (h : flattenParts mods m [] (k + 1) = .ok fm) :
    fm.defs = m.instances.flatMap (instDefsOf mods k) ++ m.defs := by
  unfold flattenParts at h
  simp only [List.forIn_nil, pure, Except.pure] at h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨s0, hs0, h⟩ := ok_bind h
  cases forIn_same (fun x hx s => by simp [he x hx]) hs0
  obtain ⟨s1, hs1, h⟩ := ok_bind h
  cases h
  have hd := forIn_defs' (D := instDefsOf mods k) (fun i _ s r hr => by
    cases hf : mods.find? (·.name == i.module) with
    | none =>
      simp only [hf, Option.isNone_none, Bool.true_and] at hr
      split at hr
      · cases hr; exact ⟨s, rfl, by simp [instDefsOf, hf]⟩
      · split at hr <;> simp [unknown, undef, bind, Except.bind] at hr
    | some N =>
      simp only [hf, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at hr
      obtain ⟨fN, hfN, hr⟩ := ok_bind hr
      cases hr
      exact ⟨_, rfl, by simp [instDefsOf, hf, hfN]⟩) hs1
  simp only [List.nil_append] at hd
  simp only [hd, List.nil_append, List.contains_nil, Bool.not_false, ite_true]
  congr 1
  rw [List.map_map]
  conv => rhs; rw [← List.map_id m.defs]
  apply List.map_congr_left
  intro ⟨d, ps, e⟩ hq
  dsimp only [Function.comp_apply, id]
  congr 2
  exact Expr.rename_self _ e [] fun y hy _ => by
    have : y ≠ "$capture" := fun h => hc _ hq (h ▸ hy)
    simp [this]

omit M in
theorem mem_units {m : Module} (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (u : (_root_.String × List _root_.String × Expr) ⊕ Instance) :
    u ∈ units m ↔ (∃ q ∈ m.defs, u = .inl q) ∨ ∃ i ∈ m.instances, u = .inr i := by
  unfold units
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map, List.mem_filter, Option.mem_toList,
    Option.map_eq_some_iff, beq_iff_eq]
  constructor
  · rintro ⟨k, hk, ⟨i, ⟨hi, -⟩, rfl⟩ | ⟨q, hq, rfl⟩⟩
    · exact .inr ⟨i, hi, rfl⟩
    · exact .inl ⟨q, List.mem_of_getElem? hq, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hq
      exact ⟨k, by omega, .inr ⟨q, by rw [List.getElem?_eq_getElem hk, e], rfl⟩⟩
    · exact ⟨i.after, by have := ha i hi; omega, .inl ⟨i, ⟨hi, rfl⟩, rfl⟩⟩

omit M in
/-- A unit of a module, flattened. -/
def unitDefs (mods : List Module) (k : _root_.Nat) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → List (_root_.String × List _root_.String × Expr)
  | .inl q => [q]
  | .inr i => instDefsOf mods k i

/-- A module that extends only standard modules, with instances among
its definitions, each without parameters, of a plain module, as
`InstOk` takes it (`UnitOk`): its meaning, `modSem`'s, is `sem`'s of
the definitions `ref` flattens it to. `bad` holds of the names the
flattening gives the substitutions, which nothing else mentions. -/
theorem flatten_instances {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U}
    (bad : _root_.String → Prop) (hfl : flattenParts mods m [] (k + 1) = .ok fm)
    (hme : ∀ x ∈ m.extends_, mods.find? (·.name == x) = none) (hmc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses)
    (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (hu : ∀ pre u post, units m = pre ++ u :: post →
      M.UnitOk mods k bad (M.scopeOf (κ ++ M.preludeScope) (pre.flatMap (unitDefs mods k))) (unitDefs mods k u) u)
    (hnw : (((units m).flatMap (unitDefs mods k)).map (·.1)).Nodup) (hnd : (fm.defs.map (·.1)).Nodup)
    (hlw : Later ((units m).flatMap (unitDefs mods k))) (hlf : Later fm.defs)
    (hsw : M.Solvable (κ ++ M.preludeScope) ((units m).flatMap (unitDefs mods k)))
    (hsf : M.Solvable (κ ++ M.preludeScope) fm.defs)
    (e : Expr) (he : ∀ y, Mentions y e → ¬ bad y) :
    M.modSem mods (k + 1) m κ e = M.sem κ fm.defs e := by
  have hext : M.extOf mods k m (κ ++ M.preludeScope) = [] := foldl_same fun ρ x hx => by simp [hme x hx]
  have hw : M.modSem mods (k + 1) m κ e = M.sem κ ((units m).flatMap (unitDefs mods k)) e := by
    unfold modSem sem
    rw [List.append_assoc, defined_units, hext, List.nil_append]
    exact den_agree e fun y hy =>
      units_agree (unitDefs mods k) (units m) _ _ (fun _ _ => rfl) hu y (he y hy)
  rw [hw]
  refine sem_reorder hnw hnd (fun q => ?_) hlw hlf hsw hsf e
  rw [flatten_units hme hmc hfl, List.mem_flatMap, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu', hq⟩
    rcases (mem_units ha u).1 hu' with ⟨q', hq', rfl⟩ | ⟨i, hi, rfl⟩
    · simp only [unitDefs, List.mem_singleton] at hq; subst hq; exact .inr hq'
    · exact .inl ⟨i, hi, hq⟩
  · rintro (⟨i, hi, hq⟩ | hq)
    · exact ⟨.inr i, (mem_units ha _).2 (.inr ⟨i, hi, rfl⟩), hq⟩
    · exact ⟨.inl q, (mem_units ha _).2 (.inl ⟨q, hq, rfl⟩), by simp [unitDefs]⟩

end Ref.Spec.Model
