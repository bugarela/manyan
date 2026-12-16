import Ref.Spec.InstanceFlat
import Ref.Spec.Free

/-!
# Flattening a module's instances

A module may have instances among its definitions. `ref`'s flattening
puts each instance's definitions (`Ref/Spec/InstanceFlat.lean`) first,
then the module's own; it keeps the module's meaning where each
instance is as `InstOk` takes it (`flatten_instances`).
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
meaning, or what an instance adds, but a name the scope has above its
last `b` bindings (SANY keeps the first). -/
noncomputable def unitScope (mods : List Module) (n : _root_.Nat) (b : _root_.Nat) (D : Scope U) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Scope U
  | .inl (x, ps, d) => (x, M.meaningOf D x ps d) :: D
  | .inr i => match mods.find? (·.name == i.module) with
    | none => D
    | some N => (M.instEntries mods n i N D).filter (fun p => !((D.take (D.length - b)).map (·.1)).contains p.1) ++ D

omit M in
theorem fold_map {α β γ : Type _} {F : List (α × β) → γ → List (α × β)} {G : List β → γ → List β}
    (E : List β) (hF : ∀ out u, (F out u).map (·.2) ++ E = G (out.map (·.2) ++ E) u) :
    ∀ (l : List γ) out, (l.foldl F out).map (·.2) ++ E = l.foldl G (out.map (·.2) ++ E)
  | [], _ => rfl
  | u :: l, out => by rw [List.foldl_cons, fold_map E hF l, hF, List.foldl_cons]

omit M in
theorem take_above {α} (A C B : List α) : (A ++ (C ++ B)).take ((A ++ (C ++ B)).length - B.length) = A ++ C := by
  rw [← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]

/-- What a module defines, the draft's, unit by unit. -/
theorem defined_units {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U} :
    (M.defined mods (n + 1) m σ).map (·.2) ++ σ =
      (units m).foldl (M.unitScope mods n σ.length) (M.extOf mods n m σ ++ σ) := by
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
    | some N =>
      simp only [hf, instEntries, List.map_append, List.map_map, List.append_assoc, List.filter_map, take_above,
        Function.comp_def]

omit M in
/-- The names an instance's flattening gives its substitutions. -/
def substNames (i : Instance) (n' : Module) : List _root_.String := ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')

theorem forIn_decl {α ε : Type} {xs : List α} {body : α → Module → Except ε (ForInStep Module)}
    {V : α → _root_.String → Prop}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → ∃ s', r = .yield s' ∧
      ∀ c, c ∈ s'.vars ++ s'.consts ↔ c ∈ s.vars ++ s.consts ∨ V x c) :
    ∀ {s out}, forIn xs s body = .ok out → ∀ c, c ∈ out.vars ++ out.consts ↔ c ∈ s.vars ++ s.consts ∨ ∃ x ∈ xs, V x c := by
  induction xs with
  | nil => intro s out h c; cases h; simp
  | cons x xs ih =>
    intro s out h c
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      obtain ⟨s', rfl, hd⟩ := hb x (List.mem_cons_self) s r hx
      rw [ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h c, hd c]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- A plain module, flattened: the constants and variables it declares,
and those the modules it extends do. -/
theorem flatten_decl {mods : List Module} : ∀ {n N fN}, Plain mods n N → flattenParts mods N [] n = .ok fN →
    ∀ c, c ∈ declared mods n N ↔ c ∈ fN.vars ++ fN.consts
  | 0, _, _, h, _, _ => h.elim
  | n + 1, N, fN, ⟨hi, _, _, he⟩, h, c => by
    unfold flattenParts at h
    simp only [List.forIn_nil, pure, Except.pure, hi] at h
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨out, hf, h⟩ := ok_bind h
    obtain ⟨out', ho, h⟩ := ok_bind h
    cases ho
    cases h
    have hd := forIn_decl (V := fun x c => match mods.find? (·.name == x) with
      | some e => c ∈ declared mods n e
      | none => False) (fun x hx s r hr => ?hb) hf c
    case hb =>
        split at hr
        · next e hfind =>
          obtain ⟨fe, hfe, hr⟩ := ok_bind hr
          cases hr
          refine ⟨_, rfl, fun c => ?_⟩
          simp only [hfind, flatten_decl (he x hx e hfind) hfe c]
          simp only [hideLocals, List.mem_append]
          constructor
          · rintro ((h | h) | (h | h))
            · exact .inr (.inl h)
            · exact .inl (.inl h)
            · exact .inr (.inr h)
            · exact .inl (.inr h)
          · rintro ((h | h) | (h | h))
            · exact .inl (.inr h)
            · exact .inr (.inr h)
            · exact .inl (.inl h)
            · exact .inr (.inl h)
        · next hnone =>
          cases hr
          refine ⟨_, rfl, fun c => ?_⟩
          split
          · next e hfind => exact absurd hfind (hnone e)
          · simp
    simp only at hd ⊢
    rw [hd, declared]
    simp only [List.mem_append, List.mem_flatMap]
    constructor
    · rintro ((⟨x, hx, hc⟩ | hc) | hc)
      · refine .inr ⟨x, hx, ?_⟩
        split at hc
        · next e hfind => simpa [hfind] using hc
        · simp at hc
      · exact .inl (.inr hc)
      · exact .inl (.inl hc)
    · rintro ((hc | hc) | ⟨x, hx, hc⟩)
      · exact .inr hc
      · exact .inl (.inr hc)
      · refine .inl (.inl ⟨x, hx, ?_⟩)
        split at hc
        · next e hfind => simpa [hfind] using hc
        · exact hc.elim

variable (M) in
/-- An instance `i` of `N`, `n'` its module flattened, as `inst_base`
takes it, where `ρ` is in scope. -/
structure InstOk (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) (ρ : Scope U) : Prop where
  params : i.params = []
  plain : Plain mods n N
  scope : Scoped mods ((flatPlain mods n N).map (·.1)) n N
  arity : ∀ v ∈ (n'.vars ++ n'.consts), (n'.arities.lookup v).getD 0 = 0
  noLambda : ∀ v ∈ (n'.vars ++ n'.consts), ∀ qs b, instEs i v ≠ .lambda qs b
  noEnabled : (∀ q ∈ n'.defs, q.2.2.enabledActs = []) ∨ ∀ v ∈ n'.vars, instKept i v
  declNodup : (n'.vars ++ n'.consts).Nodup
  defsNodup : (n'.defs.map (·.1)).Nodup
  disjoint : ∀ c ∈ (n'.vars ++ n'.consts), c ∉ n'.defs.map (·.1)
  apart : ∀ c ∈ (n'.vars ++ n'.consts), ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x
  kept : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → c ∉ substNames i n' ∧
    (ρ.lookup c = some (M.argMeaning ρ (instEs i c)) ∨ ρ.lookup c = none)
  unapplied : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → ρ.lookup c = none → c ≠ "SelectSeq" ∧
    (∀ q ∈ instanceDefs i n', ¬ Applies c q.2.2) ∧ ∀ c' ∈ (n'.vars ++ n'.consts), ¬ Applies c (instEs i c')
  substs : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ∀ z, Mentions z (instEs i c) → z ∉ substNames i n'
  values : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), M.argMeaning ρ (instEs i c) = .exp (M.den ρ (instEs i c))
  noRec : ∀ q ∈ n'.defs, ¬ Mentions q.1 q.2.2
  later : Later n'.defs
  free : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
    (y ∈ (n'.vars ++ n'.consts) ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1)
  special : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"]
  binders : ∀ q ∈ n'.defs, Untouched (instR i n') q.2.2.binders ∧ Untouched (instR i n') q.2.1 ∧
    ∀ z, Mentions z q.2.2 → instR i n' z = none → ∀ y, instR i n' y ≠ some z

theorem InstOk.base {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ : Scope U}
    (hfN : flattenParts mods N [] n = .ok fN) (h : M.InstOk mods n i N (hideLocals fN) ρ) (y : _root_.String)
    (hy : y ∉ substNames i (hideLocals fN)) :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i (hideLocals fN))).lookup y := by
  obtain ⟨hd, hl⟩ := flatten_plain h.plain hfN
  have hdefs : (hideLocals fN).defs = flatPlain mods n N := by rw [(hideLocals_plain hl).1, hd]
  have hdecl : ∀ c, c ∈ declared mods n N ↔ c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts :=
    fun c => (flatten_decl h.plain hfN c).trans Iff.rfl
  -- the kept names `ρ` does not bind, which `ρ'` binds to their free reading
  let K : _root_.String → Prop := fun c =>
    c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts ∧ instKept i c = true ∧ ρ.lookup c = none
  by_cases hyK : K y
  · refine inst_other h.params h.plain hdefs h.arity h.noLambda h.noEnabled y hy fun ⟨x, hx, e⟩ => ?_
    rw [instPre_kept hyK.2.1, String.empty_append] at e
    exact h.disjoint y hyK.1 (e ▸ hx)
  let ks := ((hideLocals fN).vars ++ (hideLocals fN).consts).filter fun c => instKept i c && (ρ.lookup c).isNone
  have hks : ∀ c, c ∈ ks ↔ K c := fun c => by
    simp only [ks, K, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none]
  have hkeys : (ks.map fun c => (c, Meaning.exp (M.free c))).map (·.1) = ks := by
    rw [List.map_map]; exact List.map_id' _
  let ρ' : Scope U := (ks.map fun c => (c, .exp (M.free c))) ++ ρ
  have hout : ∀ x, ¬ K x → ρ'.lookup x = ρ.lookup x := fun x hx =>
    lookup_app_not (by rw [hkeys]; exact fun h => hx ((hks x).1 h))
  have hin : ∀ x, K x → ρ'.lookup x = some (.exp (M.free x)) := fun x hx => by
    show ((ks.map fun c => (c, Meaning.exp (M.free c))) ++ ρ).lookup x = _
    rw [lookup_app_mem (by rw [hkeys]; exact (hks x).2 hx), lookup_map_self ((hks x).2 hx)]
  have hrel : RelF M K ρ ρ' := fun x => by
    by_cases hx : K x
    · exact .inr ⟨hx, hx.2.2, hin x hx⟩
    · exact .inl (hout x hx).symm
  have hSel : ¬ K "SelectSeq" := fun hk => (h.unapplied _ hk.1 hk.2.1 hk.2.2).1 rfl
  have hes : ∀ c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts, ∀ x, K x → ¬ Applies x (instEs i c) :=
    fun c hc x hx => (h.unapplied x hx.1 hx.2.1 hx.2.2).2.2 c hc
  have harg : ∀ c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts,
      M.argMeaning ρ (instEs i c) = M.argMeaning ρ' (instEs i c) := fun c hc => argMeaning_relF hSel hrel (hes c hc)
  have hname : ∀ c, instKept i c = true → instEs i c = .name c := fun c hk => by
    simp only [instKept, Bool.and_eq_true] at hk
    obtain ⟨-, hk⟩ := hk
    split at hk
    · next z e => simp only [beq_iff_eq] at hk; rw [e, hk]
    · exact absurd hk Bool.false_ne_true
  have h0 := inst_base (ρ := ρ') (n' := hideLocals fN) h.params h.plain h.scope hdefs hdecl h.arity
    h.noLambda h.noEnabled h.declNodup h.defsNodup h.disjoint h.apart
    (fun c hc hk => ⟨(h.kept c hc hk).1, by
      by_cases hcK : K c
      · rw [hin c hcK, hname c hk]
        unfold argMeaning
        simp only [denArgs, hin c hcK, den]
      · rw [hout c hcK, ← harg c hc]
        exact (h.kept c hc hk).2.resolve_right fun e => hcK ⟨hc, hk, e⟩⟩)
    h.substs
    (fun c hc => by
      rw [← harg c (List.mem_filter.1 hc).1, h.values c hc,
        den_agreeF hSel _ (hrel.agreeF (hes c (List.mem_filter.1 hc).1))])
    h.noRec h.later
    (fun pre q post e z hz => by
      rcases h.free pre q post e z hz with (h1 | ⟨h1, h2⟩) | h3
      · exact .inl (.inl h1)
      · by_cases hzK : K z
        · exact .inl (.inl hzK.1)
        · exact .inl (.inr ⟨h1, by rw [hout z hzK]; exact h2⟩)
      · exact .inr h3)
    h.special h.binders y hy
  have hE : M.instEntries mods n i N ρ' = M.instEntries mods n i N ρ := by
    have hσ : ((declared mods n N).map fun c => (c, M.argMeaning ρ' ((i.substs.lookup c).getD (.name c)))) =
        (declared mods n N).map fun c => (c, M.argMeaning ρ ((i.substs.lookup c).getD (.name c))) :=
      List.map_congr_left fun c hc => congrArg (c, ·) (harg c ((hdecl c).1 hc)).symm
    unfold instEntries withParams
    simp only [h.params, List.isEmpty_nil, ite_true, hσ]
  rw [lookup_append_congr _ fun _ => (hout y hyK).symm, ← hE, h0]
  exact ((scopeOf_relF hSel (fun q hq x hx => (h.unapplied x hx.1 hx.2.1 hx.2.2).2.1 q hq) hrel y).resolve_right
    fun ⟨hk, _⟩ => hyK hk).symm

/-- What an instance `InstOk` takes adds is named as its flattening's
definitions are. -/
theorem instEntries_names {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ D : Scope U}
    (hfN : flattenParts mods N [] n = .ok fN) (h : M.InstOk mods n i N (hideLocals fN) ρ) :
    ∀ p ∈ M.instEntries mods n i N D, p.1 ∈ (instanceDefs i (hideLocals fN)).map (·.1) := by
  obtain ⟨hd, hl⟩ := flatten_plain h.plain hfN
  have hdefs : (hideLocals fN).defs = flatPlain mods n N := by rw [(hideLocals_plain hl).1, hd]
  intro p hp
  unfold instEntries at hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_reverse, List.mem_eraseDups,
    List.filter_eq_self.2 fun q hq => by simpa using (defined_plain (M := M) h.plain).1 q hq] at hx
  have hx' : x ∈ (hideLocals fN).defs.map (·.1) := by rw [hdefs]; exact ((defined_plain (M := M) h.plain).2 x).1 hx
  rw [instanceDefs_simple h.params h.arity h.noLambda h.noEnabled, List.map_append, List.mem_append]
  refine .inr (List.mem_map.2 ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx'
  exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩

omit M in
/-- The definitions an instance adds, flattened: none for a standard module's. -/
def instDefsOf (mods : List Module) (k : _root_.Nat) (i : Instance) : List (_root_.String × List _root_.String × Expr) :=
  match mods.find? (·.name == i.module) with
  | none => []
  | some N => match flattenParts mods N [] k with
    | .ok fN => instanceDefs i (hideLocals fN)
    | .error _ => []

omit M in
/-- A unit of a module, flattened. -/
def unitDefs (mods : List Module) (k : _root_.Nat) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → List (_root_.String × List _root_.String × Expr)
  | .inl q => [q]
  | .inr i => instDefsOf mods k i

variable (M) in
/-- A unit of a module, where `ρ` is in scope, that mentions no name
`bad` holds and makes only such names its own: a definition, an instance
of a standard module, or one `InstOk` takes. -/
def UnitOk (mods : List Module) (n : _root_.Nat) (bad : _root_.String → Prop) (ρ : Scope U) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Prop
  | .inl q => ∀ z, Mentions z q.2.2 → ¬ bad z
  | .inr i => mods.find? (·.name == i.module) = none ∨
      ∃ N fN, mods.find? (·.name == i.module) = some N ∧ flattenParts mods N [] n = .ok fN ∧
        M.InstOk mods n i N (hideLocals fN) ρ ∧ (∀ z ∈ substNames i (hideLocals fN), bad z) ∧
        ∀ c ∈ declared mods n N, ∀ z, Mentions z (instEs i c) → ¬ bad z

/-- Unit by unit, the draft's scope and the flattening's agree but on
`bad` names, where the names the draft has above `B` are among `S` and
no instance's flattening names one of those or of a unit before it. -/
theorem units_agree {mods : List Module} {n : _root_.Nat} {bad : _root_.String → Prop} {B : Scope U} :
    ∀ (us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)) (X Fl : Scope U) (S : List _root_.String),
      (∀ y, ¬ bad y → (X ++ B).lookup y = Fl.lookup y) →
      (∀ pre u post, us = pre ++ u :: post → M.UnitOk mods n bad (M.scopeOf Fl (pre.flatMap (unitDefs mods n))) u) →
      (∀ y ∈ X.map (·.1), y ∈ S) →
      (∀ pre i post, us = pre ++ .inr i :: post → ∀ y ∈ (instDefsOf mods n i).map (·.1),
        y ∉ S ∧ y ∉ (pre.flatMap (unitDefs mods n)).map (·.1)) →
      ∀ y, ¬ bad y → (us.foldl (M.unitScope mods n B.length) (X ++ B)).lookup y =
        (M.scopeOf Fl (us.flatMap (unitDefs mods n))).lookup y
  | [], _, _, _, h, _, _, _ => h
  | u :: us, X, Fl, S, h, hu, hX, hfr => by
    rw [List.foldl_cons, List.flatMap_cons, scopeOf_append]
    have hu0 := hu [] u us rfl
    simp only [List.flatMap_nil] at hu0
    change M.UnitOk mods n bad Fl u at hu0
    have hB : ((X ++ B).take ((X ++ B).length - B.length)) = X := by
      rw [List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
    -- the unit adds `X'` above `B`, named among its flattening's names
    obtain ⟨X', hX', hn, hl⟩ : ∃ X' : Scope U, M.unitScope mods n B.length (X ++ B) u = X' ++ B ∧
        (∀ y ∈ X'.map (·.1), y ∈ S ∨ y ∈ (unitDefs mods n u).map (·.1)) ∧
        ∀ y, ¬ bad y → (X' ++ B).lookup y = (M.scopeOf Fl (unitDefs mods n u)).lookup y := by
      match u, hu0 with
      | .inl (x, ps, d), hm =>
        refine ⟨(x, M.meaningOf (X ++ B) x ps d) :: X, rfl, fun y hy => ?_, fun y hy => ?_⟩
        · simp only [List.map_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact .inr (by simp [unitDefs])
          · exact .inl (hX y hy)
        · show (((x, M.meaningOf (X ++ B) x ps d) :: (X ++ B)).lookup y) = ((x, M.meaningOf Fl x ps d) :: Fl).lookup y
          rw [meaningOf_congr fun z hz => h z (hm z hz)]
          simp only [List.lookup]
          split
          · rfl
          · exact h y hy
      | .inr i, .inl hf =>
        refine ⟨X, by simp only [unitScope, hf], fun y hy => .inl (hX y hy), fun y hy => ?_⟩
        simp only [unitDefs, instDefsOf, hf]; exact h y hy
      | .inr i, .inr ⟨N, fN, hf, hfN, hok, hsub, hes⟩ =>
        have hfresh : ∀ p ∈ M.instEntries mods n i N (X ++ B), p.1 ∉ X.map (·.1) := fun p hp hpX => by
          have hin := instEntries_names hfN hok p hp
          have : p.1 ∈ (instDefsOf mods n i).map (·.1) := by simp only [instDefsOf, hf, hfN]; exact hin
          exact (hfr [] i us rfl p.1 this).1 (hX _ hpX)
        have hfilt : (M.instEntries mods n i N (X ++ B)).filter
            (fun p => !(((X ++ B).take ((X ++ B).length - B.length)).map (·.1)).contains p.1) =
            M.instEntries mods n i N (X ++ B) := by
          rw [hB]
          exact List.filter_eq_self.2 fun p hp => by simpa using hfresh p hp
        refine ⟨M.instEntries mods n i N (X ++ B) ++ X, by simp only [unitScope, hf, hfilt, List.append_assoc],
          fun y hy => ?_, fun y hy => ?_⟩
        · rw [List.map_append, List.mem_append] at hy
          rcases hy with hy | hy
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
            exact .inr (by simp only [unitDefs, instDefsOf, hf, hfN]; exact instEntries_names hfN hok p hp)
          · exact .inl (hX y hy)
        · simp only [unitDefs, instDefsOf, hf, hfN]
          rw [List.append_assoc, instEntries_agree hok.params fun c hc => argMeaning_agree fun z hz => h z (hes c hc z hz),
            ← hok.base hfN y fun hy' => hy (hsub y hy')]
          have h' := h y hy
          simp only [List.lookup_append] at h' ⊢
          rw [h']
    rw [hX']
    refine units_agree us X' _ (S ++ (unitDefs mods n u).map (·.1)) hl (fun pre v post e => ?_)
      (fun y hy => (hn y hy).elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h))
      (fun pre i post e y hy => ?_)
    · have := hu (u :: pre) v post (by rw [e]; rfl)
      simpa only [List.flatMap_cons, scopeOf_append] using this
    · obtain ⟨h1, h2⟩ := hfr (u :: pre) i post (by rw [e]; rfl) y hy
      simp only [List.flatMap_cons, List.map_append, List.mem_append, not_or] at h2
      exact ⟨by rw [List.mem_append, not_or]; exact ⟨h1, h2.1⟩, h2.2⟩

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
/-- What the modules `m` extends flatten to, in turn. -/
def extFlat (mods : List Module) (k : _root_.Nat) (m : Module) : List (_root_.String × List _root_.String × Expr) :=
  m.extends_.flatMap fun x => match mods.find? (·.name == x) with
    | some e => flatPlain mods k e
    | none => []

/-- Where each module `m` extends is plain and its flattening names each
definition once, the scope that flattening makes and the draft's agree. -/
theorem ext_lookup {mods : List Module} {k : _root_.Nat} {m : Module} {σ : Scope U}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Plain mods k e)
    (hs : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
      Scoped mods ((extFlat mods k m).map (·.1)) k e)
    (hnd : ((extFlat mods k m).map (·.1)).Nodup) (y : _root_.String) :
    (M.scopeOf σ (extFlat mods k m)).lookup y = (M.extOf mods k m σ ++ σ).lookup y := by
  let m' : Module := { m with instances := [], defs := [], locals := [] }
  have hp' : Plain mods (k + 1) m' := ⟨rfl, rfl, by simp [m'], hp⟩
  have hF : flatPlain mods (k + 1) m' = extFlat mods k m := by
    simp only [flatPlain, extFlat, m', List.append_nil]
    congr 1
  have hs' : Scoped mods ((flatPlain mods (k + 1) m').map (·.1)) (k + 1) m' := ⟨by simp [m'], by rw [hF]; exact hs⟩
  have hD : (M.defined mods (k + 1) m' σ).map (·.2) ++ σ = M.extOf mods k m σ ++ σ :=
    defined_succ_plain (m := m') rfl σ
  rw [← hD]
  by_cases hy : y ∈ (extFlat mods k m).map (·.1)
  · rw [← hF] at hy hnd ⊢
    rw [flat_lookup hp' hs' hnd (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) y hy, lookup_app_mem]
    have := ((defined_plain (M := M) (σ := σ) hp').2 y).2 hy
    simpa [List.map_map, Function.comp_def] using this
  · rw [scopeOf_lookup hy, lookup_app_not]
    intro h
    rw [List.map_map] at h
    exact hy (hF ▸ ((defined_plain hp').2 y).1 (by simpa [Function.comp_def] using h))

/-- And names only what its flattening does. -/
theorem ext_names {mods : List Module} {k : _root_.Nat} {m : Module} {σ : Scope U}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Plain mods k e) (y : _root_.String)
    (hy : y ∈ (M.extOf mods k m σ).map (·.1)) : y ∈ (extFlat mods k m).map (·.1) := by
  let m' : Module := { m with instances := [], defs := [], locals := [] }
  have hp' : Plain mods (k + 1) m' := ⟨rfl, rfl, by simp [m'], hp⟩
  have hF : flatPlain mods (k + 1) m' = extFlat mods k m := by
    simp only [flatPlain, extFlat, m', List.append_nil]
    congr 1
  have hD : (M.defined mods (k + 1) m' σ).map (·.2) ++ σ = M.extOf mods k m σ ++ σ :=
    defined_succ_plain (m := m') rfl σ
  have hn := List.append_cancel_right (congrArg (List.map (·.1)) hD |>.trans (List.map_append ..) |>.symm.trans
    (List.map_append ..)).symm
  rw [← hF]
  refine ((defined_plain (M := M) (σ := σ) hp').2 y).1 ?_
  rw [show (M.defined mods (k + 1) m' σ).map (·.2.1) = ((M.defined mods (k + 1) m' σ).map (·.2)).map (·.1) by
    rw [List.map_map]; rfl]
  rw [hn]; exact hy

omit M in
/-- A module that extends only plain modules, flattened: what it extends,
its instances' definitions, then its own. -/
theorem flatten_parts {mods : List Module} {k : _root_.Nat} {m fm : Module}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Plain mods k e)
    (hc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (h : flattenParts mods m [] (k + 1) = .ok fm) :
    fm.defs = extFlat mods k m ++ m.instances.flatMap (fun i =>
      (instDefsOf mods k i).filter (!((m.defs.take i.after).map (·.1)).contains ·.1)) ++ m.defs := by
  unfold flattenParts at h
  simp only [List.forIn_nil, pure, Except.pure] at h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨s0, hs0, h⟩ := ok_bind h
  have he := forIn_defs' (D := fun x => match mods.find? (·.name == x) with
      | some e => flatPlain mods k e
      | none => []) (fun x hx s r hr => by
        split at hr
        · next e hfind =>
          obtain ⟨fe, hfe, hr⟩ := ok_bind hr
          cases hr
          obtain ⟨d1, l1⟩ := flatten_plain (hp x hx e hfind) hfe
          refine ⟨_, rfl, ?_⟩
          simp only [(hideLocals_plain l1).1, d1, hfind]
        · next hnone =>
          cases hr
          refine ⟨_, rfl, ?_⟩
          split
          · next e hfind => exact absurd hfind (hnone e)
          · simp) hs0
  obtain ⟨s1, hs1, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  cases h
  have hd := forIn_defs' (D := fun i => (instDefsOf mods k i).filter
      (!((m.defs.take i.after).map (·.1)).contains ·.1)) (fun i _ s r hr => by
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
  simp only [List.nil_append] at he
  rw [he] at hd
  simp only [hd, List.contains_nil, Bool.not_false, ite_true]
  unfold extFlat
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
theorem flatMap_apart {α β} {g : α → List β} {a b : α} {y : β} :
    ∀ {l : List α}, (l.flatMap g).Nodup → a ∈ l → b ∈ l → a ≠ b → y ∈ g a → y ∈ g b → False
  | [], _, ha, _, _, _, _ => by cases ha
  | c :: l, h, ha, hb, hab, hya, hyb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, hl, hd⟩ := h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact hab (ea.trans eb.symm)
    · subst ea; exact hd y hya y (List.mem_flatMap.2 ⟨b, hb', hyb⟩) rfl
    · subst eb; exact hd y hyb y (List.mem_flatMap.2 ⟨a, ha', hya⟩) rfl
    · exact flatMap_apart hl ha' hb' hab hya hyb

omit M in
theorem flatMap_congr' {α β} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (.head _), flatMap_congr' fun y hy => h y (.tail _ hy)]

omit M in
/-- Where the flattening names each definition once, an instance gives
no name the module defines before it: `flattenParts` drops none. -/
theorem inst_kept {mods : List Module} {k : _root_.Nat} {m : Module}
    (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (hnw : (((units m).flatMap (unitDefs mods k)).map (·.1)).Nodup) (i : Instance) (hi : i ∈ m.instances) :
    (instDefsOf mods k i).filter (!((m.defs.take i.after).map (·.1)).contains ·.1) = instDefsOf mods k i := by
  refine List.filter_eq_self.2 fun q hq => ?_
  cases hc : ((m.defs.take i.after).map (·.1)).contains q.1 with
  | false => rfl
  | true =>
  exfalso
  have hm : q.1 ∈ (m.defs.take i.after).map (·.1) := by simpa using hc
  obtain ⟨q', hq', e⟩ := List.mem_map.1 hm
  rw [List.map_flatMap] at hnw
  have hq2 : q ∈ unitDefs mods k (Sum.inr i) := hq
  exact flatMap_apart (a := .inr i) (b := .inl q') (y := q.1) hnw ((mem_units ha _).2 (.inr ⟨i, hi, rfl⟩))
    ((mem_units ha _).2 (.inl ⟨q', List.mem_of_mem_take hq', rfl⟩)) (by simp)
    (List.mem_map.2 ⟨q, hq2, rfl⟩) (List.mem_map.2 ⟨q', by simp [unitDefs], e⟩)

/-- A module that extends only plain modules, with instances among its
definitions, each without parameters, of a plain module, as `InstOk`
takes it (`UnitOk`): the scope it means its expressions in, `modSem`'s,
gives each name but those `bad` holds of (the names the flattening gives
the substitutions) the meaning the definitions `ref` flattens it to give
it, in any order `D` that defines each name before it is used. -/
theorem flatten_agree {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U}
    (bad : _root_.String → Prop) (hfl : flattenParts mods m [] (k + 1) = .ok fm)
    (hpe : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Plain mods k e)
    (hse : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
      Scoped mods ((extFlat mods k m).map (·.1)) k e)
    (hmc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (hu : ∀ pre u post, units m = pre ++ u :: post →
      M.UnitOk mods k bad (M.scopeOf (κ ++ M.preludeScope) (extFlat mods k m ++ pre.flatMap (unitDefs mods k))) u)
    (hnw : ((extFlat mods k m ++ (units m).flatMap (unitDefs mods k)).map (·.1)).Nodup)
    (D : List (_root_.String × List _root_.String × Expr)) (hD : ∀ q, q ∈ D ↔ q ∈ fm.defs)
    (hnd : (D.map (·.1)).Nodup)
    (hlw : Later (extFlat mods k m ++ (units m).flatMap (unitDefs mods k))) (hlf : Later D)
    (hsw : M.Solvable (κ ++ M.preludeScope) (extFlat mods k m ++ (units m).flatMap (unitDefs mods k)))
    (hsf : M.Solvable (κ ++ M.preludeScope) D) :
    ∀ y, ¬ bad y → ((M.defined mods (k + 1) m (κ ++ M.preludeScope)).map (·.2) ++ (κ ++ M.preludeScope)).lookup y =
      (M.scopeOf (κ ++ M.preludeScope) D).lookup y := by
  have hp : ∀ q, q ∈ extFlat mods k m ++ (units m).flatMap (unitDefs mods k) ↔ q ∈ D := by
    refine fun q => (?_ : _ ↔ _).trans (hD q).symm
    have hnu := (List.nodup_append.1 (List.map_append ▸ hnw)).2.1
    rw [flatten_parts hpe hmc hfl, flatMap_congr' fun i hi => inst_kept ha hnu i hi,
      List.append_assoc, List.mem_append, List.mem_append, List.mem_append,
      List.mem_flatMap, List.mem_flatMap]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨u, hu', hq⟩
      rcases (mem_units ha u).1 hu' with ⟨q', hq', rfl⟩ | ⟨i, hi, rfl⟩
      · simp only [unitDefs, List.mem_singleton] at hq; subst hq; exact .inr hq'
      · exact .inl ⟨i, hi, hq⟩
    · rintro (⟨i, hi, hq⟩ | hq)
      · exact ⟨.inr i, (mem_units ha _).2 (.inr ⟨i, hi, rfl⟩), hq⟩
      · exact ⟨.inl q, (mem_units ha _).2 (.inl ⟨q, hq, rfl⟩), by simp [unitDefs]⟩
  intro y hy
  rw [defined_units, ← scopeOf_reorder hnw hnd hp hlw hlf hsw hsf y, scopeOf_append]
  have hne := (List.nodup_append.1 (List.map_append ▸ hnw)).1
  refine units_agree (B := κ ++ M.preludeScope) (units m) (M.extOf mods k m (κ ++ M.preludeScope)) _
    ((extFlat mods k m).map (·.1)) (fun z _ => (ext_lookup hpe hse hne z).symm)
    (fun pre u post h => by rw [← scopeOf_append]; exact hu pre u post h) (fun z hz => ext_names hpe z hz)
    (fun pre i post e z hz => ?_) y hy
  rw [e] at hnw
  simp only [List.flatMap_append, List.flatMap_cons, unitDefs, List.map_append] at hnw
  have h1 := List.nodup_append.1 hnw
  have h2 := List.nodup_append.1 h1.2.1
  exact ⟨fun hE => h1.2.2 z hE z (by simp [hz]) rfl, fun hP => h2.2.2 z hP z (by simp [hz]) rfl⟩

/-- A module that extends only plain modules, with instances among its
definitions, each without parameters, of a plain module, as `InstOk`
takes it (`UnitOk`): its meaning, `modSem`'s, is `sem`'s of the
definitions `ref` flattens it to, in any order `D` that defines each
name before it is used. `bad` holds of the names the flattening gives
the substitutions, which nothing else mentions. -/
theorem flatten_instances {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U}
    (bad : _root_.String → Prop) (hfl : flattenParts mods m [] (k + 1) = .ok fm)
    (hpe : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Plain mods k e)
    (hse : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
      Scoped mods ((extFlat mods k m).map (·.1)) k e)
    (hmc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (hu : ∀ pre u post, units m = pre ++ u :: post →
      M.UnitOk mods k bad (M.scopeOf (κ ++ M.preludeScope) (extFlat mods k m ++ pre.flatMap (unitDefs mods k))) u)
    (hnw : ((extFlat mods k m ++ (units m).flatMap (unitDefs mods k)).map (·.1)).Nodup)
    (D : List (_root_.String × List _root_.String × Expr)) (hD : ∀ q, q ∈ D ↔ q ∈ fm.defs)
    (hnd : (D.map (·.1)).Nodup)
    (hlw : Later (extFlat mods k m ++ (units m).flatMap (unitDefs mods k))) (hlf : Later D)
    (hsw : M.Solvable (κ ++ M.preludeScope) (extFlat mods k m ++ (units m).flatMap (unitDefs mods k)))
    (hsf : M.Solvable (κ ++ M.preludeScope) D)
    (e : Expr) (he : ∀ y, Mentions y e → ¬ bad y) :
    M.modSem mods (k + 1) m κ e = M.sem κ D e := by
  unfold modSem sem
  rw [List.append_assoc]
  exact den_agree e fun y hy => flatten_agree bad hfl hpe hse hmc ha hu hnw D hD hnd hlw hlf hsw hsf y (he y hy)

end Ref.Spec.Model
