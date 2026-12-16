import Ref.Spec.Flatten
import Ref.Spec.Order

/-!
# Flattening an instance

What `ref`'s flattening makes of `I == INSTANCE N WITH c <- e` (no
parameters, constants of arity 0, no `ENABLED` in `N`): a definition
`I!$c == e` for each constant and variable `c` of `N`, then each
definition `D` of `N` as `I!D`, `N`'s names in it renamed so
(`instanceDefs_simple`). Each `I!D` means, in the scope where the
instance is, what `D` means in `N` where each `c` means what `e` does
there and the prelude's operators their own (`instance_step`): the
meaning `Ref/Spec/Instance.lean` gives `I!D`.
-/

namespace Ref

/-- The renaming a named instance `i` of `n` without parameters makes. -/
def instR (i : Instance) (n : Module) (x : String) : Option String :=
  if (n.vars ++ n.consts).contains x then some (i.name ++ "!" ++ "$" ++ x)
  else if (n.defs.map (·.1)).contains x then some (i.name ++ "!" ++ x) else none

theorem markEnabled_nil (ds : List String) (e : Expr) : e.markEnabled [] ds = e := by
  unfold Expr.markEnabled; simp

theorem filterMap_eq_map_of {α β} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x (.head _), List.map_cons, filterMap_eq_map_of fun y hy => h y (.tail _ hy)]

theorem isEmpty_bang (s : String) : (s ++ "!").isEmpty = false := by
  cases h : (s ++ "!").isEmpty
  · rfl
  · have := congrArg String.length (String.isEmpty_iff.1 h); simp at this

theorem instanceDefs_simple {i : Instance} {n : Module} (hp : i.params = []) (hn : i.name.isEmpty = false)
    (ha : ∀ v ∈ n.vars ++ n.consts, (n.arities.lookup v).getD 0 = 0)
    (hl : ∀ v ∈ n.vars ++ n.consts, ∀ qs b, (i.substs.lookup v).getD (.name v) ≠ .lambda qs b)
    (he : ∀ q ∈ n.defs, q.2.2.enabledActs = []) :
    instanceDefs i n = (n.vars ++ n.consts).map (fun v => (i.name ++ "!" ++ "$" ++ v, [], (i.substs.lookup v).getD (.name v))) ++
      n.defs.map fun q => (i.name ++ "!" ++ q.1, q.2.1, q.2.2.rename (renamer (instR i n)) q.2.1) := by
  have hpne := isEmpty_bang i.name
  have hall : (n.defs.all fun x => x.2.2.enabledActs.isEmpty) = true := by
    simp only [List.all_eq_true]; intro q hq; simp [he q hq]
  unfold instanceDefs
  simp only [hp, hn, hpne, hall, List.length_nil, List.range_zero, List.map_nil, List.nil_append, Bool.false_eq_true,
    ite_false, ite_true, Bool.false_and, List.isEmpty_nil, markEnabled_nil, List.append_nil, List.contains_nil,
    Bool.false_or, Bool.or_false]
  congr 1
  · refine filterMap_eq_map_of fun v hv => ?_
    have hc : (n.vars ++ n.consts).contains v = true := by simpa using hv
    simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, Function.comp]
    have h0 := ha v hv
    have hl0 := hl v hv
    rw [h0]
    cases hs : (List.lookup v i.substs).getD (Expr.name v) with
    | lambda qs body => exact absurd hs (hl0 qs body)
    | _ => rfl
  · refine List.map_congr_left fun q _ => ?_
    refine congrArg (fun f => (i.name ++ "!" ++ q.1, q.2.1, Expr.rename f q.2.1 q.2.2)) (funext fun x => ?_)
    unfold renamer instR
    by_cases hd : (n.vars ++ n.consts).contains x = true
    · have h0 := ha x (by simpa using hd)
      have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x = true := by
        simp only [List.contains_append, hd, Bool.true_or]
      simp only [hown, hd, h0, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true,
        Bool.false_or, Option.map_some]
      congr 1; funext a; cases a <;> rfl
    · have hd' : (n.vars ++ n.consts).contains x = false := by simpa using hd
      by_cases hdef : (n.defs.map (·.1)).contains x = true
      · have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x = true := by
          simp only [List.contains_append, hdef, Bool.or_true]
        simp only [hown, hd', hdef, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
          Bool.true_or, Option.map_some]
        congr 1; funext a; cases a <;> rfl
      · have hdef' : (n.defs.map (·.1)).contains x = false := by simpa using hdef
        have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x = false := by
          simp only [List.contains_append, hdef', hd', Bool.or_false]
        simp only [hown, hd', hdef', Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Option.map_none]

end Ref

namespace Ref.Spec.Model
open Ref
variable {U : Type _} {M : Model U}

/-- `r`, and `x` renamed `x'`. -/
def extR (r : _root_.String → Option _root_.String) (x x' : _root_.String) : _root_.String → Option _root_.String :=
  fun y => if y = x then some x' else r y

theorem Ren.consRen {r : _root_.String → Option _root_.String} {F T : Scope U} (h : Ren r F T) {x x' : _root_.String}
    (μ : Meaning U) (hx : r x = none) (hx' : ∀ y, r y ≠ some x') :
    Ren (extR r x x') ((x', μ) :: F) ((x, μ) :: T) := by
  refine ⟨fun z hz hi => ?_, fun z z' hr => ?_⟩
  · have hzx : z ≠ x := fun e => by simp [extR, e] at hz
    have hzx' : z ≠ x' := fun e => hi x (by simp [extR, e])
    have hrz : r z = none := by simpa [extR, hzx] using hz
    have hi' : ∀ y, r y ≠ some z := fun y hy => by
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy
      · exact hi y (by simp [extR, hyx, hy])
    simp only [List.lookup, beq_false_of_ne hzx, beq_false_of_ne hzx']
    exact h.1 z hrz hi'
  · by_cases hzx : z = x
    · subst hzx
      simp only [extR, ite_true, Option.some.injEq] at hr
      subst hr
      simp [List.lookup]
    · have hr' : r z = some z' := by simpa [extR, hzx] using hr
      have hne : z' ≠ x' := fun e => hx' z (e ▸ hr')
      simp only [List.lookup, beq_false_of_ne hne, beq_false_of_ne hzx]
      exact h.2 z z' hr'

theorem Untouched.of_extR {r : _root_.String → Option _root_.String} {x x' : _root_.String} {S : List _root_.String}
    (hx : r x = none) (h : Untouched (extR r x x') S) : Untouched r S := by
  refine ⟨fun y hy => ?_, fun z z' hr hm => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; exact hx
    · have := h.1 y hy; simpa [extR, hyx] using this
  · have hzx : z ≠ x := fun e => by subst e; rw [hx] at hr; cases hr
    exact h.2 z z' (by simp [extR, hzx, hr]) hm

theorem rename_extR {r : _root_.String → Option _root_.String} {x x' : _root_.String} {d : Expr} {B : List _root_.String}
    (hd : ¬ Mentions x d) : d.rename (renamer (extR r x x')) B = d.rename (renamer r) B :=
  rename_congr d B fun z _ hz _ => by
    have hzx : z ≠ x := fun e => hd (e ▸ hz)
    simp [renamer, extR, hzx]

/-- A definition renamed, `x` to `x'` and the names it uses by `r`, means
in a scope `r` renames what it means unrenamed. -/
theorem meaningOf_rename {r : _root_.String → Option _root_.String} {F T : Scope U} (h : Ren r F T)
    {x x' : _root_.String} {ps : List _root_.String} {d : Expr} (hx : r x = none) (hx' : ∀ y, r y ≠ some x')
    (hc : Untouched (extR r x x') ["@", "$self", "$any", "SelectSeq"])
    (hU : Untouched (extR r x x') d.binders) (hp : Untouched (extR r x x') ps)
    (hI : ∀ z, Mentions z d → ∀ y, extR r x x' y ≠ some z) (hrec : ps = [] → ¬ Mentions x d)
    (hs : ps ≠ [] → ∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: T) d) :
    M.meaningOf F x' ps (d.rename (renamer (extR r x x')) ps) = M.meaningOf T x ps d := by
  by_cases hp0 : ps = []
  · subst hp0
    have hm := hrec rfl
    unfold meaningOf
    simp only [List.isEmpty_nil, ite_true]
    rw [rename_extR hm]
    congr 1
    refine den_rename (hc.of_extR hx) d h (fun _ h => by cases h) (hU.of_extR hx) fun z hz y hy => ?_
    have hyx : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
    exact hI z hz y (by simp [extR, hyx, hy])
  · have key : ∀ G : List (Arg U) → Exp U, ∀ as,
        M.den (M.bindParams ps as ++ (x', .op G) :: F) (d.rename (renamer (extR r x x')) ps) =
        M.den (M.bindParams ps as ++ (x, .op G) :: T) d := fun G as =>
      den_rename hc d ((h.consRen (.op G) hx hx').push _ (hp.mono fun y hy => keys_zip hy)) hp.1 hU hI
    have hP : (fun G : List (Arg U) → Exp U => ∀ as, G as =
          M.den (M.bindParams ps as ++ (x', .op G) :: F) (d.rename (renamer (extR r x x')) ps)) =
        (fun G => ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: T) d) := by
      funext G; simp only [key]
    have h2 := hs hp0
    have h1 : ∃ G : List (Arg U) → Exp U, ∀ as, G as =
        M.den (M.bindParams ps as ++ (x', .op G) :: F) (d.rename (renamer (extR r x x')) ps) := by
      rw [show (∃ G, _) = _ from congrArg Exists hP]; exact h2
    unfold meaningOf opOf
    simp only [List.isEmpty_iff, hp0, ite_false, dif_pos h1, dif_pos h2]
    congr 1
    simp only [hP]

/-- `r`, and each of `defs` renamed by `g`. -/
def extAll (g : _root_.String → _root_.String) :
    (_root_.String → Option _root_.String) → List (_root_.String × List _root_.String × Expr) → _root_.String → Option _root_.String
  | r, [] => r
  | r, (x, _, _) :: l => extAll g (extR r x (g x)) l

omit M in
theorem extAll_not {g : _root_.String → _root_.String} {z : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, z ∉ l.map (·.1) → extAll g r l z = r z
  | _, [], _ => rfl
  | r, (x, _, _) :: l, hz => by
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    rw [extAll, extAll_not hz.2]
    simp [extR, hz.1]

omit M in
/-- What `extAll` renames is what `r` does, or one of `l`. -/
theorem extAll_some {g : _root_.String → _root_.String} {z z' : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, extAll g r l z = some z' →
      r z = some z' ∨ (z ∈ l.map (·.1) ∧ z' = g z)
  | _, [], h => .inl h
  | r, (x, _, _) :: l, h => by
    rw [extAll] at h
    rcases extAll_some h with h | ⟨hm, e⟩
    · by_cases hzx : z = x
      · subst hzx; simp [extR] at h; exact .inr ⟨by simp, h.symm⟩
      · simp only [extR, hzx, ite_false] at h; exact .inl h
    · exact .inr ⟨by simp [hm], e⟩

omit M in
theorem extAll_mono {g : _root_.String → _root_.String} {y z : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, (l.map (·.1)).Nodup → r y = some z →
      (∀ q ∈ l, r q.1 = none) → extAll g r l y = some z
  | _, [], _, h, _ => h
  | r, (x, _, _) :: l, hn, h, hl => by
    rw [extAll]
    have hn' := List.nodup_cons.1 hn
    refine extAll_mono hn'.2 ?_ fun q hq => ?_
    · have hyx : y ≠ x := fun e => by subst e; rw [hl _ (.head _)] at h; cases h
      simp [extR, hyx, h]
    · have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [extR, hqx, hl q (.tail _ hq)]

theorem Untouched.sub {r r' : _root_.String → Option _root_.String} {S : List _root_.String} (h : Untouched r S)
    (hs : ∀ y z, r' y = some z → r y = some z) : Untouched r' S := by
  refine ⟨fun y hy => ?_, fun z z' hr hm => h.2 z z' (hs z z' hr) hm⟩
  cases hr : r' y with
  | none => rfl
  | some z => have := hs y z hr; rw [h.1 y hy] at this; cases this

/-- Definitions, each mentioning none after it, renamed by `g` and the
names they use renamed alike: over scopes `r` renames, each renamed
name means what it does unrenamed. -/
theorem scopeOf_rename (g : _root_.String → _root_.String) :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) (r : _root_.String → Option _root_.String) (F T : Scope U),
      Ren r F T → (l.map (·.1)).Nodup → (∀ q ∈ l, r q.1 = none) → (∀ q ∈ l, ∀ y, r y ≠ some (g q.1)) →
      (∀ q ∈ l, ∀ q' ∈ l, g q.1 = g q'.1 → q.1 = q'.1) → Later l → M.Solvable T l →
      Untouched (extAll g r l) ["@", "$self", "$any", "SelectSeq"] →
      (∀ q ∈ l, Untouched (extAll g r l) q.2.2.binders ∧ Untouched (extAll g r l) q.2.1 ∧
        ∀ z, Mentions z q.2.2 → ∀ y, extAll g r l y ≠ some z) →
      Ren (extAll g r l) (M.scopeOf F (l.map fun q => (g q.1, q.2.1, q.2.2.rename (renamer (extAll g r l)) q.2.1)))
        (M.scopeOf T l)
  | [], _, _, _, h, _, _, _, _, _, _, _, _ => h
  | (x, ps, d) :: l, r, F, T, h, hn, hr, hg, hinj, hl, hs, hc, hQ => by
    have hn' := List.nodup_cons.1 hn
    have hx : r x = none := hr _ (.head _)
    have hx' : ∀ y, r y ≠ some (g x) := hg _ (.head _)
    -- what the rest is renamed by, the same
    have hR : extAll g r ((x, ps, d) :: l) = extAll g (extR r x (g x)) l := rfl
    rw [hR] at hc hQ ⊢
    have hsub : ∀ y z, extR r x (g x) y = some z → extAll g (extR r x (g x)) l y = some z := fun y z h =>
      extAll_mono hn'.2 h fun q hq => by
        have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
        simp [extR, hqx, hr q (.tail _ hq)]
    obtain ⟨hU, hp, hI⟩ := hQ _ (.head _)
    have hl0 := hl [] (x, ps, d) l rfl
    have hren : d.rename (renamer (extAll g (extR r x (g x)) l)) ps = d.rename (renamer (extR r x (g x))) ps :=
      rename_congr d ps fun z _ hz _ => by
        have hzl : z ∉ l.map (·.1) := fun hm => hl0.1 z hm hz
        simp only [renamer, extAll_not hzl]
    have hmean := meaningOf_rename (M := M) h hx hx' (hc.sub hsub) (hU.sub hsub) (hp.sub hsub)
      (fun z hz y hy => hI z hz y (hsub y z hy)) hl0.2
      (fun hp0 => by simpa [scopeOf] using hs [] x ps d l rfl hp0)
    simp only [List.map_cons]
    rw [scopeOf_cons, scopeOf_cons, hren, hmean]
    refine scopeOf_rename g l (extR r x (g x)) _ _ (h.consRen _ hx hx') hn'.2 (fun q hq => ?_) (fun q hq y hy => ?_)
      (fun q hq q' hq' e => hinj q (.tail _ hq) q' (.tail _ hq') e) (fun pre q post e => hl ((x, ps, d) :: pre) q post (by rw [e]; rfl))
      (fun pre z qs e post he hq0 => by
        have := hs ((x, ps, d) :: pre) z qs e post (by rw [he]; rfl) hq0
        simpa [scopeOf_cons] using this) hc (fun q hq => hQ q (.tail _ hq))
    · have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [extR, hqx, hr q (.tail _ hq)]
    · by_cases hyx : y = x
      · subst hyx
        simp only [extR, ite_true, Option.some.injEq] at hy
        have hqx : q.1 ≠ y := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
        exact hqx (hinj q (.tail _ hq) _ (.head _) hy.symm)
      · simp only [extR, hyx, ite_false] at hy
        exact hg q (.tail _ hq) y hy

/-- A definition that does not apply itself has an operator satisfying it. -/
theorem solvable_of_not {T : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} (hx : ¬ Mentions x d) :
    ∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: T) d := by
  refine ⟨fun as => M.den (M.bindParams ps as ++ T) d, fun as => den_agree d fun y hy => ?_⟩
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  rw [List.lookup_append, List.lookup_append]
  congr 1
  simp [List.lookup, beq_false_of_ne hyx]

theorem solvable_all {T : Scope U} : ∀ {l : List (_root_.String × List _root_.String × Expr)},
    (∀ q ∈ l, ¬ Mentions q.1 q.2.2) → M.Solvable T l := by
  intro l h pre x ps d post e _
  exact solvable_of_not (h (x, ps, d) (by rw [e]; simp))

/-- Definitions made over scopes that agree on what `S` holds, each
mentioning only names `S` holds and those of definitions before it, agree
on those and on their own names. -/
theorem scopeOf_agree_later (S : _root_.String → Prop) :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) {ρa ρb : Scope U}, (∀ y, S y → ρa.lookup y = ρb.lookup y) →
      (∀ pre q post, l = pre ++ q :: post → ∀ y, Mentions y q.2.2 → S y ∨ y ∈ pre.map (·.1)) →
      ∀ y, (S y ∨ y ∈ l.map (·.1)) → (M.scopeOf ρa l).lookup y = (M.scopeOf ρb l).lookup y
  | [], _, _, h, _, y, hy => h y (by simpa using hy)
  | (x, ps, d) :: l, ρa, ρb, h, hm, y, hy => by
    rw [scopeOf_cons, scopeOf_cons]
    have hmean : M.meaningOf ρa x ps d = M.meaningOf ρb x ps d := meaningOf_congr fun z hz => by
      rcases hm [] (x, ps, d) l rfl z hz with hs | hs
      · exact h z hs
      · simp at hs
    rw [hmean]
    refine scopeOf_agree_later (fun z => S z ∨ z = x) l (fun z hz => ?_) (fun pre q post e z hz => ?_) y ?_
    · simp only [List.lookup]
      split
      · rfl
      · next hne => exact h z (hz.resolve_right (by simpa using hne))
    · rcases hm ((x, ps, d) :: pre) q post (by rw [e]; rfl) z hz with hs | hs
      · exact .inl (.inl hs)
      · simp only [List.map_cons, List.mem_cons] at hs
        rcases hs with hs | hs
        · exact .inl (.inr hs)
        · exact .inr hs
    · simp only [List.map_cons, List.mem_cons] at hy
      rcases hy with hy | hy | hy
      · exact .inl (.inl hy)
      · exact .inl (.inr hy)
      · exact .inr hy

omit M in
theorem extAll_at {g : _root_.String → _root_.String} {x : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, (l.map (·.1)).Nodup → x ∈ l.map (·.1) →
      extAll g r l x = some (g x)
  | _, [], _, hx => by simp at hx
  | r, (y, _, _) :: l, hn, hx => by
    rw [extAll]
    have hn' := List.nodup_cons.1 hn
    by_cases hxy : x = y
    · subst hxy
      rw [extAll_not hn'.1]
      simp [extR]
    · exact extAll_at hn'.2 (by simpa [hxy] using hx)

/-- Each substitution's definition, in the scope above which they are
made, means what its expression does there, the expressions mentioning
none of their names. -/
theorem substs_lookup {ρ : Scope U} {decl : List _root_.String} {imgc : _root_.String → _root_.String}
    {es : _root_.String → Expr} (hn : (decl.map imgc).Nodup)
    (hes : ∀ c ∈ decl, ∀ z, Mentions z (es c) → z ∉ decl.map imgc) {c : _root_.String} (hc : c ∈ decl) :
    (M.scopeOf ρ (decl.map fun c => (imgc c, [], es c))).lookup (imgc c) = some (.exp (M.den ρ (es c))) := by
  obtain ⟨pre, post, hd⟩ := List.append_of_mem hc
  have hm : (decl.map fun c => (imgc c, ([] : List _root_.String), es c)) =
      pre.map (fun c => (imgc c, [], es c)) ++ (imgc c, [], es c) :: post.map fun c => (imgc c, [], es c) := by
    rw [hd]; simp
  have hn' : (decl.map imgc).Nodup := hn
  rw [hd] at hn'
  simp only [List.map_append, List.map_cons] at hn'
  have hpost : imgc c ∉ (post.map fun c => (imgc c, ([] : List _root_.String), es c)).map (·.1) := by
    simp only [List.map_map]
    exact (List.nodup_cons.1 (List.nodup_append.1 hn').2.1).1
  rw [scopeOf_at hm hpost]
  unfold meaningOf
  simp only [List.isEmpty_nil, ite_true]
  congr 2
  refine den_agree _ fun z hz => scopeOf_lookup fun h => ?_
  simp only [List.map_map] at h
  have : z ∈ decl.map imgc := by rw [hd]; simp only [List.map_append, List.mem_append]; exact .inl (by simpa using h)
  exact hes c hc z hz this

omit M in
theorem lookup_map_self {α} {f : _root_.String → α} {z : _root_.String} :
    ∀ {l : List _root_.String}, z ∈ l → (l.map fun c => (c, f c)).lookup z = some (f z)
  | c :: l, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hz : z = c
    · subst hz; simp
    · simp only [beq_false_of_ne hz]
      exact lookup_map_self (List.mem_of_ne_of_mem hz h)

/-- What an instance renames its module's constants and variables to. -/
def declR (decl : List _root_.String) (imgc : _root_.String → _root_.String) : _root_.String → Option _root_.String :=
  fun z => if z ∈ decl then some (imgc z) else none

/-- An instance, flattened: over the scope `ρ` where it is, a definition
for each constant and variable `c` of its module (`imgc c`, its
substitution `es c`), then each definition of the module renamed (`g x`):
each `g x` means what `x` does in the module where each `c` means what
`es c` does at the instance, and the prelude's operators their own. -/
theorem instance_step {ρ : Scope U} {decl : List _root_.String} {imgc g : _root_.String → _root_.String}
    {es : _root_.String → Expr} {defs : List (_root_.String × List _root_.String × Expr)}
    (hdn : decl.Nodup) (hin : (decl.map imgc).Nodup) (hnd : (defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ decl, c ∉ defs.map (·.1))
    (hg : ∀ x ∈ defs.map (·.1), ∀ x' ∈ defs.map (·.1), g x = g x' → x = x')
    (hcg : ∀ c ∈ decl, ∀ x ∈ defs.map (·.1), imgc c ≠ g x)
    (hes : ∀ c ∈ decl, ∀ z, Mentions z (es c) → z ∉ decl.map imgc)
    (harg : ∀ c ∈ decl, M.argMeaning ρ (es c) = .exp (M.den ρ (es c)))
    (hrec : ∀ q ∈ defs, ¬ Mentions q.1 q.2.2) (hl : Later defs)
    (hm : ∀ pre q post, defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (extAll g (declR decl imgc) defs) ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ defs, Untouched (extAll g (declR decl imgc) defs) q.2.2.binders ∧
      Untouched (extAll g (declR decl imgc) defs) q.2.1 ∧
      ∀ z, Mentions z q.2.2 → ∀ y, extAll g (declR decl imgc) defs y ≠ some z) :
    ∀ x ∈ defs.map (·.1), (M.scopeOf ρ ((decl.map fun c => (imgc c, [], es c)) ++
        defs.map fun q => (g q.1, q.2.1, q.2.2.rename (renamer (extAll g (declR decl imgc) defs)) q.2.1))).lookup (g x) =
      (M.scopeOf ((decl.map fun c => (c, M.argMeaning ρ (es c))) ++ M.preludeScope) defs).lookup x := by
  intro x hx
  let F0 := M.scopeOf ρ (decl.map fun c => (imgc c, [], es c))
  let T0 : Scope U := (decl.map fun c => (c, M.argMeaning ρ (es c))) ++ F0
  have hkeys : (decl.map fun c => (c, M.argMeaning ρ (es c))).map (·.1) = decl := by
    rw [List.map_map]; exact List.map_id' _
  have hbase : Ren (declR decl imgc) F0 T0 := by
    refine ⟨fun z hz _ => ?_, fun z z' hr => ?_⟩
    · have hzd : z ∉ decl := fun h => by simp [declR, h] at hz
      show F0.lookup z = T0.lookup z
      rw [lookup_app_not (by rw [hkeys]; exact hzd)]
    · have hzd : z ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hr
      simp only [declR, hzd, ite_true, Option.some.injEq] at hr
      subst hr
      show F0.lookup (imgc z) = T0.lookup z ∧ (F0.lookup (imgc z)).isSome
      rw [substs_lookup hin hes hzd, lookup_app_mem (by rw [hkeys]; exact hzd), lookup_map_self hzd, harg z hzd]
      simp
  have hren := scopeOf_rename (M := M) g defs (declR decl imgc) F0 T0 hbase hnd
    (fun q hq => by
      have : q.1 ∉ decl := fun h => hdisj q.1 h (List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [declR, this])
    (fun q hq y hy => by
      have hyd : y ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hy
      simp only [declR, hyd, ite_true, Option.some.injEq] at hy
      exact hcg y hyd q.1 (List.mem_map.2 ⟨q, hq, rfl⟩) hy)
    (fun q hq q' hq' e => hg _ (List.mem_map.2 ⟨q, hq, rfl⟩) _ (List.mem_map.2 ⟨q', hq', rfl⟩) e)
    hl (solvable_all hrec) hc hq
  rw [scopeOf_append, (hren.2 x (g x) (extAll_at hnd hx)).1]
  refine (scopeOf_agree_later (fun y => y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y))
    defs (fun y hy => ?_) hm x (.inr hx)).symm
  rcases hy with hy | ⟨hy1, hy2⟩
  · rw [lookup_app_mem (by rw [hkeys]; exact hy), lookup_app_mem (by rw [hkeys]; exact hy)]
  · by_cases hyd : y ∈ decl
    · rw [lookup_app_mem (by rw [hkeys]; exact hyd), lookup_app_mem (by rw [hkeys]; exact hyd)]
    · rw [lookup_app_not (by rw [hkeys]; exact hyd), lookup_app_not (by rw [hkeys]; exact hyd)]
      show M.preludeScope.lookup y = (M.scopeOf ρ _).lookup y
      rw [scopeOf_lookup (by simpa [List.map_map] using hy1), hy2]

end Ref.Spec.Model
