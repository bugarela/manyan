import Ref.Spec.FlatCheck
import Ref.Spec.Decide

/-!
# The module as written

`ref proof`'s theorems (`model_invariant_holds` and the others) are of
the module `ref` checks: `flatten`'s, its instances' and extended
modules' definitions made its own. Here they are of the module as
written, its meaning `modSem`'s, where `writtenOk?` holds: flattening
added no definitions of parts (`withParts`) nor renamed a parameter
(`Module.paramsApart`), the configuration substitutes nothing, and
`flatOk?` holds of each expression the model is of.
-/

namespace Ref.Spec.Model
open Ref

/-- The first states of `md`, its expressions read in module `m` of
`mods` as written: `modelInit` with `modSem` for `sem`. -/
def writtenInit (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) (mods : List Module)
    (m : Module) (vars : List _root_.String) (md : Ref.Model) (s : _root_.String → U) : Prop :=
  (∀ x ∉ vars, s x = M.default) ∧ (∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e ⟨s, s, false⟩) ↔ pos = true)) ∧
  ∀ e ∈ md.constraints, M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e ⟨s, s, false⟩)

/-- A step of `md`, its expressions read in module `m` of `mods` as
written: `modelStep` with `modSem` for `sem`. -/
def writtenStep (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) (mods : List Module)
    (m : Module) (vars : List _root_.String) (md : Ref.Model) (s s' : _root_.String → U) : Prop :=
  (∀ x ∉ vars, s' x = M.default) ∧
    (∀ e, (e, ([] : Env)) ∈ md.box → M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e ⟨s, s', false⟩)) ∧
    (∀ e ∈ md.constraints, M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e ⟨s', s', false⟩)) ∧
    ∀ e ∈ md.actionConstraints, M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e ⟨s, s', false⟩)

/-- The expressions `modelInit` and `modelStep` read of `md`. -/
def modelExprs (md : Ref.Model) : List Expr :=
  md.init.filterMap (fun | .atom (e, _) _ => some e | _ => none) ++ md.box.map (·.1) ++ md.constraints ++
    md.actionConstraints

theorem init_mem {md : Ref.Model} {e pos} (h : Ltl.atom (e, ([] : Env)) pos ∈ md.init) : e ∈ modelExprs md :=
  by simp only [modelExprs, List.mem_append]; exact .inl (.inl (.inl (List.mem_filterMap.2 ⟨_, h, rfl⟩)))

theorem box_mem {md : Ref.Model} {e} (h : (e, ([] : Env)) ∈ md.box) : e ∈ modelExprs md :=
  by simp only [modelExprs, List.mem_append]; exact .inl (.inl (.inr (List.mem_map.2 ⟨_, h, rfl⟩)))

theorem constraint_mem {md : Ref.Model} {e} (h : e ∈ md.constraints) : e ∈ modelExprs md := by
  simp only [modelExprs, List.mem_append]; exact .inl (.inr h)

theorem actionConstraint_mem {md : Ref.Model} {e} (h : e ∈ md.actionConstraints) : e ∈ modelExprs md := by
  simp only [modelExprs, List.mem_append]; exact .inr h

/-- The definitions of `m` as written, in order: what it extends, then
its own and its instances'. -/
def writtenDefs (mods : List Module) (m : Module) : List (_root_.String × List _root_.String × Expr) :=
  extFlat mods mods.length m ++ (units m).flatMap (unitDefs mods mods.length)

/-- Where `flatOk?` holds of each of `es`, each means in `m` as written
what it means in `D`. -/
theorem written_sem {U : Type _} {M : Model U} {mods : List Module} {m fm : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Γ : List (_root_.String × Val)} {es : List Expr}
    (hfl : flattenParts mods m [] (mods.length + 1) = .ok fm) (h : es.all (flatOk? mods mods.length m fm D (Γ.map (·.1))) = true)
    {ι : _root_.String → U} (hsw : M.Solvable (M.constScope ι Γ ++ M.preludeScope) (writtenDefs mods m))
    (hsf : M.Solvable (M.constScope ι Γ ++ M.preludeScope) D) :
    ∀ e ∈ es, M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e = M.sem (M.constScope ι Γ) D e :=
  fun e he => flatOk?_sound hfl (List.all_eq_true.1 h e he) hsw hsf

universe u in
/-- `model_invariant_holds` of the module as written: where `ref model`
reports an invariant of a module not violated, of such a configuration
and the checkers find the module and what `ref model` checks of it of
the fragment, and `flatOk?` holds of the invariant and each expression
of the model, the invariant holds at every state of every behavior of
the specification, each read in the module as written (`modSem`), in
every model of TLAPS's axioms where the constants are as ref has them. -/
theorem written_invariant_holds {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants)
    (hwr : (e :: modelExprs md).all (flatOk? mods mods.length m₀ fm (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1))) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (writtenDefs mods m₀) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      ∀ b : _root_.Nat → _root_.String → V,
      writtenInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ writtenStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        mods m₀ m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.modSem mods (mods.length + 1) m₀
        (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) e ⟨b k, b k, false⟩) := by
  intro V M hM ι hι hsw hsf b hi hs k
  have key := written_sem (M := M) hfl hwr hsw hsf
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  rw [key e (.head _)]
  refine model_invariant_holds h3 hsub hw hmd hord hok hspec h hxe hinv hx V M hM ι hι hsf b ?_ (fun i => ?_) k
  · obtain ⟨h1, h2, h3⟩ := hi
    exact ⟨h1, fun e pos h' => by rw [← hm e (init_mem h')]; exact h2 e pos h',
      fun e h' => by rw [← hm e (constraint_mem h')]; exact h3 e h'⟩
  · refine (hs i).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, fun e h' => ?_, fun e h' => ?_, fun e h' => ?_⟩
    · rw [← hm e (box_mem h')]; exact h2 e h'
    · rw [← hm e (constraint_mem h')]; exact h3 e h'
    · rw [← hm e (actionConstraint_mem h')]; exact h4 e h'

/-- The specification of `md`, its expressions read in module `m` of
`mods` as written: `specSys` with `modSem` for `sem`. -/
def writtenSys (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) (mods : List Module)
    (m : Module) (md : Ref.Model) : Sys State where
  init s := ∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e (M.moment ι s s)) ↔ pos = true)
  step s t := ∀ e, (e, ([] : Env)) ∈ md.box →
    M.holds (M.modSem mods (mods.length + 1) m (M.constScope ι Γ) e (M.moment ι s t))

universe u in
/-- `model_invariant_violated` of the module as written: where `ref
model` reports an invariant violated, and `flatOk?` holds of it and of
each expression of the model besides, a run of the specification read
in the module as written (`modSem`) ends at a state the invariant is
false of, in every model of TLAPS's axioms where the constants are as
ref has them. -/
theorem written_invariant_violated {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true)
    (hwr : ∀ e, (x, e) ∈ md.invariants → (e :: modelExprs md).all (flatOk? mods mods.length m₀ fm
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1))) = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (writtenDefs mods m₀) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (writtenSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ md).init (p 0) ∧
      (∀ i < k, (writtenSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ md).step
        (p i) (p (i + 1))) ∧
      ¬ M.holds (M.modSem mods (mods.length + 1) m₀
        (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) e (M.moment ι (p k) (p k))) := by
  obtain ⟨e, hxe, k, p, hp⟩ := model_invariant_violated h3 hsub hw hmd hord hok hspec h hinv
  refine ⟨e, hxe, k, p, fun V M hM ι hι hsw hsf => ?_⟩
  have key := written_sem (M := M) hfl (hwr e hxe) hsw hsf
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  obtain ⟨h1, h2, h3⟩ := hp V M hM ι hι hsf
  refine ⟨fun e pos h' => ?_, fun i hi e h' => ?_, by rw [key e (.head _)]; exact h3⟩
  · rw [hm e (init_mem h')]; exact h1 e pos h'
  · rw [hm e (box_mem h')]; exact h2 i hi e h'

universe u in
/-- `model_deadlock_reached` of the module as written: where `ref model`
reports a deadlock, and `flatOk?` holds of the next-state action and of
each expression of the model besides, a run of the specification read in
the module as written (`modSem`) ends at a state the action allows no
step from, in every model of TLAPS's axioms where the constants are as
ref has them. -/
theorem written_deadlock_reached {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {d} (h : md.ReportsDeadlock d)
    (hwr : ∀ a, md.next = some a → (a.1 :: modelExprs md).all (flatOk? mods mods.length m₀ fm
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1))) = true) :
    ∃ a, md.next = some a ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (writtenDefs mods m₀) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (writtenSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ md).init (p 0) ∧
      (∀ i < k, (writtenSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ md).step (p i) (p (i + 1))) ∧
      ∀ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) →
        ¬ M.holds (M.modSem mods (mods.length + 1) m₀ (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) a.1
          ⟨(M.moment ι (p k) (p k)).cur, m', false⟩) := by
  obtain ⟨a, ha, k, p, hp⟩ := model_deadlock_reached h3 hsub hw hmd hord hok hspec hnext h
  refine ⟨a, ha, k, p, fun V M hM ι hι hsw hsf => ?_⟩
  have key := written_sem (M := M) hfl (hwr a ha) hsw hsf
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  obtain ⟨h1, h2, h3⟩ := hp V M hM ι hι hsf
  refine ⟨fun e pos h' => ?_, fun i hi e h' => ?_, fun m' hm' => by rw [key a.1 (.head _)]; exact h3 m' hm'⟩
  · rw [hm e (init_mem h')]; exact h1 e pos h'
  · rw [hm e (box_mem h')]; exact h2 i hi e h'

universe u in
/-- `model_deadlock_free` of the module as written: where `ref model`
reports no deadlock, and `flatOk?` holds of the next-state action and of
each expression of the model besides, the action allows a step from
every state of every behavior of the specification, each read in the
module as written (`modSem`), in every model of TLAPS's axioms where the
constants are as ref has them. -/
theorem written_deadlock_free {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    (hdl : md.deadlock = true) {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a)
    (hwr : ∀ a, md.next = some a → (a.1 :: modelExprs md).all (flatOk? mods mods.length m₀ fm
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1))) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (writtenDefs mods m₀) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      ∀ b : _root_.Nat → _root_.String → V,
      writtenInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ writtenStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) mods m₀ m.vars md (b i) (b (i + 1))) →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) ∧
        M.holds (M.modSem mods (mods.length + 1) m₀ (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) a.1 ⟨b k, m', false⟩) := by
  intro V M hM ι hι hsw hsf b hi hs k
  have key := written_sem (M := M) hfl (hwr a hna) hsw hsf
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  simp only [key a.1 (.head _)]
  refine model_deadlock_free h3 hsub hw hmd hord hok hspec hnext hdl h hd hna V M hM ι hι hsf b ?_ (fun i => ?_) k
  · obtain ⟨h1, h2, h3⟩ := hi
    exact ⟨h1, fun e pos h' => by rw [← hm e (init_mem h')]; exact h2 e pos h',
      fun e h' => by rw [← hm e (constraint_mem h')]; exact h3 e h'⟩
  · refine (hs i).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, fun e h' => ?_, fun e h' => ?_, fun e h' => ?_⟩
    · rw [← hm e (box_mem h')]; exact h2 e h'
    · rw [← hm e (constraint_mem h')]; exact h3 e h'
    · rw [← hm e (actionConstraint_mem h')]; exact h4 e h'

/-- Whether the theorems above apply to the invariant or next-state
action `e` of `md`, a model of module `m` of `mods`, of the definitions
`D` over constants `Γ`. -/
def asWritten (mods : List Module) (m : Module) (md : Ref.Model) (D : List (_root_.String × List _root_.String × Expr))
    (Γ : List _root_.String) (e : Expr) : Bool :=
  match flattenParts mods m [] (mods.length + 1) with
  | .ok fm => (e :: modelExprs md).all (flatOk? mods mods.length m fm D Γ)
  | .error _ => false

end Ref.Spec.Model
