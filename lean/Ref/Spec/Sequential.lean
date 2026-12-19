import Ref.Spec.Instance
import Ref.Spec.Rename

/-!
# Modules whose definitions mention none after them

Where no unit of a module mentions a definition after it, nor a
definition without parameters itself, each run of its units is one unit
(`runsBy_flat`), and what the module defines (`defined`) is what its
units define one by one, an operator as `opOf` gives it (`definedSeq`,
`defined_seq`). The proofs of flattening reason of `definedSeq`.
-/

namespace Ref.Spec.Model
variable {U : Type _} (M : Model U)

/-- What module `m` defines, unit by unit, each in the scope of those
before it. -/
noncomputable def definedSeq (mods : List Module) : _root_.Nat → Module → Scope U → List (Bool × _root_.String × Meaning U)
  | 0, _, _ => []
  | n + 1, m, σ =>
    let ext : Scope U := extWith mods (fun e => definedSeq mods n e σ) m
    (units m).foldl (fun out u =>
      let ρ := out.map (·.2) ++ ext ++ σ
      match u with
      | .inl (x, ps, d) =>
        (!m.locals.contains x, x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: out
      | .inr i => match mods.find? (·.name == i.module) with
        | none => out
        | some N =>
          let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
            (c, M.substMeaning (declaredOp mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
          let pre := if i.name.isEmpty then "" else i.name ++ "!"
          let names := (((definedSeq mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
          let seen := out.map (·.2.1) ++ ext.map (·.1)
          (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
            (((definedSeq mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))) ++ out)
      [] ++ ext.map ((true, ·))

omit M in
/-- Each definition mentions none made after it, nor itself unless an operator. -/
def Later (defs : List (_root_.String × List _root_.String × Expr)) : Prop :=
  ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Uses y q) ∧ (q.2.1 = [] → ¬ Mentions q.1 q.2.2)

omit M in
theorem Later.left {P Q : List (_root_.String × List _root_.String × Expr)} (h : Later (P ++ Q)) : Later P :=
  fun pre q post e => by
    have := h pre q (post ++ Q) (by rw [e]; simp)
    exact ⟨fun y hy => this.1 y (by simp only [List.map_append, List.mem_append]; exact .inl hy), this.2⟩

omit M in
theorem Later.right {P Q : List (_root_.String × List _root_.String × Expr)} (h : Later (P ++ Q)) : Later Q :=
  fun pre q post e => h (P ++ pre) q post (by rw [e]; simp)

omit M in
theorem Later.mid {P Q R : List (_root_.String × List _root_.String × Expr)} (h : Later (P ++ Q ++ R)) : Later Q :=
  fun pre q post e => by
    have := h (P ++ pre) q (post ++ R) (by rw [e]; simp)
    exact ⟨fun y hy => this.1 y (by simp only [List.map_append, List.mem_append]; exact .inl hy), this.2⟩

omit M in
/-- No unit of `m`, nor of a module it extends or instantiates, mentions
a definition after it, nor a definition without parameters itself. -/
def UnitsFlat (mods : List Module) : _root_.Nat → Module → Prop
  | 0, _ => True
  | n + 1, m =>
    (∀ pre u post, units m = pre ++ u :: post → ∀ y ∈ post.flatMap unitNames, ¬ unitMentions mods n y u) ∧
    (∀ q, .inl q ∈ units m → q.2.1 = [] → ¬ Mentions q.1 q.2.2) ∧
    (∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → UnitsFlat mods n e) ∧
    (∀ i, .inr i ∈ units m → ∀ N, mods.find? (·.name == i.module) = some N → UnitsFlat mods n N)

/-- Units none of which mentions a definition after it run one by one. -/
theorem runFold_seq {τ : Type v} {d : τ → List _root_.String} {m : _root_.String → τ → Prop}
    {E : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)} {s0 : List _root_.String}
    {base : Scope U} {l : List τ} (h : ∀ pre u post, l = pre ++ u :: post → ∀ y ∈ post.flatMap d, ¬ m y u) :
    M.runFold d m E s0 base l = l.foldl (fun out u => M.runStep d m E s0 base out [u]) [] := by
  unfold runFold; rw [runsBy_flat l h, List.foldl_map]

omit M in
theorem foldl_congr_mem {α β : Type _} {f g : α → β → α} : ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ a, f a b = g a b) →
    l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h b (.head _) a]
    exact foldl_congr_mem l _ fun b' hb => h b' (.tail _ hb)

/-- Where no unit mentions a definition after it, what a module defines
is what its units define one by one. -/
theorem defined_seq {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, UnitsFlat mods n m →
    ∀ σ : Scope U, M.defined mods n m σ = M.definedSeq mods n m σ
  | 0, _, _, _ => rfl
  | n + 1, m, ⟨hl, hself, hext, hinst⟩, σ => by
    have hE : extWith mods (fun e => M.defined mods n e σ) m = extWith mods (fun e => M.definedSeq mods n e σ) m :=
      foldl_congr_mem _ _ fun x hx ρ => by
        split
        · next e he => exact congrArg (fun l => ρ ++ (l.filter (·.1)).map (·.2)) (defined_seq (hext x hx e he) σ)
        · rfl
    rw [defined, definedSeq]
    simp only []
    rw [hE, M.runFold_seq hl]
    congr 1
    refine foldl_congr_mem _ _ fun u hu out => ?_
    unfold runStep
    simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append]
    generalize extWith mods (fun e => M.definedSeq mods n e σ) m = E
    rcases u with ⟨x, ps, d⟩ | i
    · have hc : (∃ u ∈ [(Sum.inl (x, ps, d) : (_root_.String × List _root_.String × Expr) ⊕ Instance)],
          ∃ y ∈ List.flatMap unitNames [Sum.inl (x, ps, d)], unitMentions mods n y u) ↔ Uses x (x, ps, d) := by
        simp [unitNames, unitMentions]
      by_cases hm : Uses x (x, ps, d)
      · have hne : ps.isEmpty = false := by
          cases ps with
          | nil => exact absurd hm.1 (hself _ hu rfl)
          | cons => rfl
        rw [ite_pos (hc.2 hm)]
        have hF : (fun ρr => List.map (fun x => x.snd) [(!m.locals.contains x, x,
              M.plainMeaning (ρr ++ List.map (fun x => x.snd) out ++ (E ++ σ)) ps d)]) =
            M.opMean (List.map (fun x => x.snd) out ++ E ++ σ) x ps d :=
          funext fun ρr => by simp [plainMeaning, opMean, hne, List.append_assoc]
        simp only []
        rw [hF]
        simp [knot, readOff, readOffAt, knotKinds, opMean, Meaning.isOp, hne, List.append_assoc]
        rfl
      · rw [ite_neg (mt hc.1 hm)]
        have hp : ¬ Mentions x d ∨ x ∈ ps := by
          rcases Classical.em (x ∈ ps) with hp | hp
          · exact .inr hp
          · exact .inl fun h' => hm ⟨h', hp⟩
        simp [plainMeaning, M.opOf_plain hp, List.append_assoc]
    · rw [ite_neg (by simp [unitNames])]
      simp only []
      cases hN : List.find? (fun x => x.name == i.module) mods with
      | none => rfl
      | some N => simp only [defined_seq (hinst i hu N hN), List.append_assoc, List.nil_append]

end Ref.Spec.Model
