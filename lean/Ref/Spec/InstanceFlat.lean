import Ref.Spec.Flatten
import Ref.Spec.Order

/-!
# Flattening an instance

What `ref`'s flattening makes of `I == INSTANCE N WITH c <- e` or
`INSTANCE N WITH c <- e` (no parameters, constants of arity 0, no
`ENABLED` in `N`): a definition `I!$c == e` (`N$c == e`) for each
constant and variable `c` of `N`, but one an unnamed instance leaves as
it is (`c <- c`), then each definition `D` of `N` as `I!D` (`D`), `N`'s
names in it renamed so (`instanceDefs_simple`). Each `I!D` means, in
the scope where the instance is, what `D` means in `N` where each `c`
means what `e` does there and the prelude's operators their own
(`instance_step`, `inst_base`): the meaning `Ref/Spec/Instance.lean`
gives `I!D`. So flattening a module with one such instance keeps its
meaning (`flatten_instance`).
-/

namespace Ref

/-- What instance `i` puts before each name of its module: `I!`, or
nothing where it has no name. -/
def instPre (i : Instance) : String := if i.name.isEmpty then "" else i.name ++ "!"

/-- What instance `i` substitutes for `v`: by default, `v`. -/
def instEs (i : Instance) (v : String) : Expr := (i.substs.lookup v).getD (.name v)

/-- A constant or variable `v` an instance without a name gives `v`:
the instance leaves it as it is. -/
def instKept (i : Instance) (v : String) : Bool :=
  (instPre i).isEmpty && match instEs i v with | .name y => y == v | _ => false

/-- The name instance `i` of `n` gives `x`: `I!x` (`x`, unnamed), or a
name no module can write, `I!$x` (`N$x`), for a constant or variable
`x` it substitutes. -/
def instInner (i : Instance) (n : Module) (x : String) : String :=
  if !(n.vars ++ n.consts).contains x || instKept i x then instPre i ++ x
  else (if (instPre i).isEmpty then i.module else instPre i) ++ "$" ++ x

/-- The renaming instance `i` of `n`, without parameters, makes. -/
def instR (i : Instance) (n : Module) (x : String) : Option String :=
  if (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x then some (instInner i n x) else none

theorem markEnabled_nil (ds : List String) (e : Expr) : e.markEnabled [] ds = e := by
  unfold Expr.markEnabled; simp

theorem filterMap_eq_map_of {α β} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x (.head _), List.map_cons, filterMap_eq_map_of fun y hy => h y (.tail _ hy)]

theorem filterMap_ite {α β} {c : α → Bool} {h g : α → β} :
    ∀ {l : List α}, (∀ v ∈ l, c v = false → h v = g v) →
      l.filterMap (fun v => if c v = true then none else some (h v)) = (l.filter (!c ·)).map g
  | [], _ => rfl
  | v :: l, hv => by
    rw [List.filterMap_cons, List.filter_cons]
    cases hc : c v
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.map_cons,
        hv v (.head _) hc, filterMap_ite fun w hw => hv w (.tail _ hw)]
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, filterMap_ite fun w hw => hv w (.tail _ hw)]

theorem isEmpty_bang (s : String) : (s ++ "!").isEmpty = false := by
  cases h : (s ++ "!").isEmpty
  · rfl
  · have := congrArg String.length (String.isEmpty_iff.1 h); simp at this

theorem instanceDefs_simple {i : Instance} {n : Module} (hp : i.params = [])
    (ha : ∀ v ∈ n.vars ++ n.consts, (n.arities.lookup v).getD 0 = 0)
    (hl : ∀ v ∈ n.vars ++ n.consts, ∀ qs b, instEs i v ≠ .lambda qs b)
    (he : ∀ q ∈ n.defs, q.2.2.enabledActs = []) :
    instanceDefs i n = ((n.vars ++ n.consts).filter (!instKept i ·)).map (fun v => (instInner i n v, [], instEs i v)) ++
      n.defs.map fun q => (instPre i ++ q.1, q.2.1, q.2.2.rename (renamer (instR i n)) q.2.1) := by
  have hall : (n.defs.all fun x => x.2.2.enabledActs.isEmpty) = true := by
    simp only [List.all_eq_true]; intro q hq; simp [he q hq]
  unfold instanceDefs
  simp only [hp, hall, List.length_nil, List.range_zero, List.map_nil, List.nil_append, Bool.false_eq_true,
    ite_false, ite_true, List.isEmpty_nil, markEnabled_nil, List.append_nil, List.contains_nil,
    Bool.false_or, Bool.or_false]
  congr 1
  · refine filterMap_ite fun v hv _ => ?_
    have h0 := ha v hv
    have hl0 := hl v hv
    unfold instEs at hl0
    rw [h0]
    split
    · next qs body heq => exact absurd heq (hl0 qs body)
    · next heq => cases heq
    · rfl
  · refine List.map_congr_left fun q _ => ?_
    refine congrArg (fun f => (instPre i ++ q.1, q.2.1, Expr.rename f q.2.1 q.2.2)) (funext fun x => ?_)
    unfold renamer instR
    by_cases hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x = true
    · simp only [hown, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Option.map_some]
      congr 1; funext a; cases a
      · rfl
      · have hc : (!(n.vars ++ n.consts).contains x || (List.lookup x n.arities).getD 0 == 0) = true := by
          by_cases hd : (n.vars ++ n.consts).contains x = true
          · rw [ha x (by simpa using hd)]; simp
          · simp only [Bool.not_eq_true] at hd; simp only [hd, Bool.not_false, Bool.true_or]
        simp only [hc, ite_true]
        rfl
    · simp only [Bool.not_eq_true] at hown
      simp only [hown, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Option.map_none]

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
  rename_congr d B fun z _ hz a => congrFun (renameAct_of_eq (by
    have hzx : z ≠ x := fun e => hd (e ▸ hz)
    simp [renamer, extR, hzx])) a

/-- A definition renamed, `x` to `x'` and the names it uses by `r`, means
in a scope `r` renames what it means unrenamed. -/
theorem meaningOf_rename {r : _root_.String → Option _root_.String} {F T : Scope U} (h : Ren r F T)
    {x x' : _root_.String} {ps : List _root_.String} {d : Expr} (hx : r x = none) (hx' : ∀ y, r y ≠ some x')
    (hc : Untouched (extR r x x') ["@", "$self", "$any", "SelectSeq"])
    (hU : Untouched (extR r x x') d.binders) (hp : Untouched (extR r x x') ps)
    (hI : ∀ z, Mentions z d → extR r x x' z = none → ∀ y, extR r x x' y ≠ some z) (hrec : ps = [] → ¬ Mentions x d)
    (hs : ps ≠ [] → ∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: T) d) :
    M.meaningOf F x' ps (d.rename (renamer (extR r x x')) ps) = M.meaningOf T x ps d := by
  by_cases hp0 : ps = []
  · subst hp0
    have hm := hrec rfl
    unfold meaningOf
    simp only [List.isEmpty_nil, ite_true]
    rw [rename_extR hm]
    congr 1
    refine den_rename (hc.of_extR hx) d h (fun _ h => by cases h) (hU.of_extR hx) fun z hz hzn y hy => ?_
    have hyx : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
    have hzx : z ≠ x := fun e => hm (e ▸ hz)
    exact hI z hz (by simp [extR, hzx, hzn]) y (by simp [extR, hyx, hy])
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
        ∀ z, Mentions z q.2.2 → extAll g r l z = none → ∀ y, extAll g r l y ≠ some z) →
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
      rename_congr d ps fun z _ hz a => congrFun (renameAct_of_eq (by
        have hzl : z ∉ l.map (·.1) := fun hm => hl0.1 z hm hz
        simp only [renamer, extAll_not hzl])) a
    have hmean := meaningOf_rename (M := M) h hx hx' (hc.sub hsub) (hU.sub hsub) (hp.sub hsub)
      (fun z hz hzn y hy => hI z hz (by rw [extAll_not fun hm => hl0.1 z hm hz]; exact hzn) y (hsub y z hy)) hl0.2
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
theorem instance_step {ρ : Scope U} {decl : List _root_.String} {kp : _root_.String → Bool}
    {imgc g : _root_.String → _root_.String}
    {es : _root_.String → Expr} {defs : List (_root_.String × List _root_.String × Expr)}
    (hdn : decl.Nodup) (hin : ((decl.filter (!kp ·)).map imgc).Nodup) (hnd : (defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ decl, c ∉ defs.map (·.1))
    (hg : ∀ x ∈ defs.map (·.1), ∀ x' ∈ defs.map (·.1), g x = g x' → x = x')
    (hcg : ∀ c ∈ decl, ∀ x ∈ defs.map (·.1), imgc c ≠ g x)
    (hkept : ∀ c ∈ decl, kp c → imgc c = c ∧ c ∉ (decl.filter (!kp ·)).map imgc ∧
      ρ.lookup c = some (M.argMeaning ρ (es c)))
    (hes : ∀ c ∈ decl.filter (!kp ·), ∀ z, Mentions z (es c) → z ∉ (decl.filter (!kp ·)).map imgc)
    (harg : ∀ c ∈ decl.filter (!kp ·), M.argMeaning ρ (es c) = .exp (M.den ρ (es c)))
    (hrec : ∀ q ∈ defs, ¬ Mentions q.1 q.2.2) (hl : Later defs)
    (hm : ∀ pre q post, defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (extAll g (declR decl imgc) defs) ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ defs, Untouched (extAll g (declR decl imgc) defs) q.2.2.binders ∧
      Untouched (extAll g (declR decl imgc) defs) q.2.1 ∧
      ∀ z, Mentions z q.2.2 → extAll g (declR decl imgc) defs z = none → ∀ y, extAll g (declR decl imgc) defs y ≠ some z) :
    ∀ x ∈ defs.map (·.1), (M.scopeOf ρ (((decl.filter (!kp ·)).map fun c => (imgc c, [], es c)) ++
        defs.map fun q => (g q.1, q.2.1, q.2.2.rename (renamer (extAll g (declR decl imgc) defs)) q.2.1))).lookup (g x) =
      (M.scopeOf ((decl.map fun c => (c, M.argMeaning ρ (es c))) ++ M.preludeScope) defs).lookup x := by
  intro x hx
  let F0 := M.scopeOf ρ ((decl.filter (!kp ·)).map fun c => (imgc c, [], es c))
  let T0 : Scope U := (decl.map fun c => (c, M.argMeaning ρ (es c))) ++ F0
  have hkeys : (decl.map fun c => (c, M.argMeaning ρ (es c))).map (·.1) = decl := by
    rw [List.map_map]; exact List.map_id' _
  have hF0 : ∀ y, y ∉ (decl.filter (!kp ·)).map imgc → F0.lookup y = ρ.lookup y := fun y hy =>
    scopeOf_lookup (by rw [List.map_map]; simpa using hy)
  have hbase : Ren (declR decl imgc) F0 T0 := by
    refine ⟨fun z hz _ => ?_, fun z z' hr => ?_⟩
    · have hzd : z ∉ decl := fun h => by simp [declR, h] at hz
      show F0.lookup z = T0.lookup z
      rw [lookup_app_not (by rw [hkeys]; exact hzd)]
    · have hzd : z ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hr
      simp only [declR, hzd, ite_true, Option.some.injEq] at hr
      subst hr
      show F0.lookup (imgc z) = T0.lookup z ∧ (F0.lookup (imgc z)).isSome
      rw [lookup_app_mem (by rw [hkeys]; exact hzd), lookup_map_self hzd]
      cases hk : kp z
      · have hzf : z ∈ decl.filter (!kp ·) := List.mem_filter.2 ⟨hzd, by simp [hk]⟩
        rw [substs_lookup hin hes hzf, harg z hzf]
        simp
      · obtain ⟨h1, h2, h3⟩ := hkept z hzd hk
        rw [h1, hF0 z h2, h3]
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
      show M.preludeScope.lookup y = F0.lookup y
      rw [hF0 y fun h => hy1 (by
        obtain ⟨c, hc, e⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨c, (List.mem_filter.1 hc).1, e⟩), hy2]

omit M in
theorem units_one_aux {m : Module} {i : Instance} (hi : m.instances = [i]) (ha : i.after ≤ m.defs.length) :
    ∀ k, (List.range k).flatMap (fun k => (m.instances.filter (·.after == k)).map Sum.inr ++ (m.defs[k]?.map Sum.inl).toList) =
        if k ≤ i.after then (m.defs.take k).map Sum.inl
        else (m.defs.take i.after).map Sum.inl ++ Sum.inr i :: ((m.defs.take k).drop i.after).map Sum.inl
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, units_one_aux hi ha k, hi]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil]
    rw [List.take_add_one]
    by_cases h1 : k + 1 ≤ i.after
    · have h2 : k ≤ i.after := by omega
      have h3 : (i.after == k) = false := by simp; omega
      simp only [h1, h2, h3, ite_true, Bool.false_eq_true, ite_false, List.map_nil, List.nil_append, List.map_append]
      cases m.defs[k]? <;> rfl
    · simp only [h1, ite_false]
      by_cases h2 : k ≤ i.after
      · have h4 : i.after = k := by omega
        subst h4
        simp only [h2, ite_true, beq_self_eq_true, List.map_cons, List.map_nil]
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
        cases m.defs[i.after]? <;> simp
      · have h3 : (i.after == k) = false := by simp; omega
        simp only [h2, h3, ite_false, Bool.false_eq_true, List.map_nil, List.nil_append]
        rw [List.drop_append_of_le_length (by simp; omega)]
        cases m.defs[k]? <;> simp

omit M in
theorem units_one {m : Module} {i : Instance} (hi : m.instances = [i]) (ha : i.after ≤ m.defs.length) :
    units m = (m.defs.take i.after).map Sum.inl ++ Sum.inr i :: (m.defs.drop i.after).map Sum.inl := by
  unfold units
  rw [units_one_aux hi ha, if_neg (by omega), List.take_of_length_le (l := m.defs) (i := m.defs.length + 1) (by omega)]

omit M in
theorem foldl_same {α β} {f : α → β → α} : ∀ {l : List β} {a : α}, (∀ a, ∀ x ∈ l, f a x = a) → l.foldl f a = a
  | [], _, _ => rfl
  | x :: l, a, h => by rw [List.foldl_cons, h a x (.head _), foldl_same fun a y hy => h a y (.tail _ hy)]

omit M in
theorem fold_one {α β γ δ : Type _} {F : List (α × β) → (γ ⊕ δ) → List (α × β)} {G : List β → γ → List β}
    (σ : List β) (hF : ∀ out q, (F out (.inl q)).map (·.2) ++ σ = G (out.map (·.2) ++ σ) q) (i : δ)
    (E : List β → List β) (hE : ∀ out, (F out (.inr i)).map Prod.snd = E (out.map Prod.snd ++ σ) ++ out.map Prod.snd)
    (l1 l2 : List γ) :
    ((l1.map Sum.inl ++ Sum.inr i :: l2.map Sum.inl).foldl F []).map Prod.snd ++ σ =
      l2.foldl G (E (l1.foldl G σ) ++ l1.foldl G σ) := by
  rw [List.foldl_append, List.foldl_cons, fold_inl σ hF, hE, List.append_assoc]
  have h1 := fold_inl σ hF l1 []
  simp only [List.map_nil, List.nil_append] at h1
  rw [h1]

variable (M) in
/-- What an instance `i` of `N` adds where `ρ` is in scope: each name
`N` exports, `x`, as `I!x`. -/
noncomputable def instEntries (mods : List Module) (n : _root_.Nat) (i : Instance) (N : Module) (ρ : Scope U) : Scope U :=
  let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
    (c, M.argMeaning ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
  let pre := if i.name.isEmpty then "" else i.name ++ "!"
  let names := (((M.defined mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
  names.reverse.map (fun x => (pre ++ x, M.withParams i.params ρ fun ρ' =>
    (((M.defined mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default)))

/-- A module with one instance: its definitions before
the instance, what the instance adds, then those after. -/
theorem defined_one {mods : List Module} {n : _root_.Nat} {m N : Module} {i : Instance} {σ : Scope U}
    (hi : m.instances = [i]) (ha : i.after ≤ m.defs.length) (hfind : mods.find? (·.name == i.module) = some N) :
    (M.defined mods (n + 1) m σ).map (·.2) ++ σ =
      M.scopeOf (M.instEntries mods n i N (M.scopeOf (M.extOf mods n m σ ++ σ) (m.defs.take i.after)) ++
        M.scopeOf (M.extOf mods n m σ ++ σ) (m.defs.take i.after)) (m.defs.drop i.after) := by
  rw [defined, units_one hi ha, List.map_append, List.map_map, List.append_assoc]
  unfold scopeOf extOf
  have e : ∀ l : Scope U, List.map ((fun x : Bool × _root_.String × Meaning U => x.2) ∘ (true, ·)) l = l := fun l => by
    simp [Function.comp_def]
  rw [e]
  refine fold_one _ ?_ i _ (fun out => ?_) _ _
  · intro out q; obtain ⟨x, ps, d⟩ := q; simp only [List.map_cons, List.append_assoc, List.cons_append]
  · simp only [hfind, List.map_append, List.map_map, List.append_assoc]
    rfl

omit M in
theorem lookup_prefix {α} {p z : _root_.String} {f : _root_.String → α} :
    ∀ {l : List _root_.String}, z ∈ l → (l.map fun x => (p ++ x, f x)).lookup (p ++ z) = some (f z)
  | x :: l, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hz : z = x
    · subst hz; simp
    · have : (p ++ z == p ++ x) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hz ((String.append_right_inj p).mp e)
      simp only [this]
      exact lookup_prefix (List.mem_of_ne_of_mem hz h)

omit M in
theorem lookup_prefix_not {α} {p y : _root_.String} {f : _root_.String → α} :
    ∀ {l : List _root_.String}, (∀ x ∈ l, y ≠ p ++ x) → (l.map fun x => (p ++ x, f x)).lookup y = none
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.lookup]
    have : (y == p ++ x) = false := by simpa using h x (.head _)
    simp only [this]
    exact lookup_prefix_not fun x hx => h x (.tail _ hx)

variable (M) in
/-- The constants and variables of `N` given their meanings where `ρ`
is, and the prelude. -/
noncomputable def σN (mods : List Module) (n : _root_.Nat) (i : Instance) (N : Module) (ρ : Scope U) : Scope U :=
  (declared mods n N).map (fun c => (c, M.argMeaning ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope

/-- What a named instance, without parameters, of a plain module adds:
`I!x` for each `x` the module defines, meaning what `x` does there. -/
theorem instEntries_lookup {mods : List Module} {n : _root_.Nat} {i : Instance} {N : Module} {ρ : Scope U}
    (hp : i.params = []) (hN : Plain mods n N)
    (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N) (hnd : ((flatPlain mods n N).map (·.1)).Nodup)
    {x : _root_.String} (hx : x ∈ (flatPlain mods n N).map (·.1)) :
    (M.instEntries mods n i N ρ).lookup (instPre i ++ x) =
      (M.scopeOf (M.σN mods n i N ρ) (flatPlain mods n N)).lookup x := by
  have hflags := (defined_plain (M := M) (σ := M.σN mods n i N []) hN).1
  have hnames := (defined_plain (M := M) (σ := M.σN mods n i N []) hN).2
  have hfilt : ∀ σ : Scope U, (M.defined mods n N σ).filter (·.1) = M.defined mods n N σ := fun σ =>
    List.filter_eq_self.2 fun q hq => by simpa using (defined_plain (M := M) (σ := σ) hN).1 q hq
  have hmem : x ∈ ((((M.defined mods n N (M.σN mods n i N [])).filter (·.1)).map (·.2.1)).eraseDups).reverse := by
    rw [List.mem_reverse, List.mem_eraseDups, hfilt]; exact (hnames x).2 hx
  have hfl := flat_lookup (M := M) (σ := M.σN mods n i N ρ) hN hs hnd (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) x hx
  unfold instEntries instPre
  simp only [hp]
  simp only [σN] at hmem hfilt
  rw [lookup_prefix hmem]
  simp only [withParams, List.isEmpty_nil, ite_true, hfilt]
  have hk : x ∈ ((M.defined mods n N (M.σN mods n i N ρ)).map (·.2)).map (·.1) := by
    rw [List.map_map]; exact ((defined_plain (M := M) (σ := M.σN mods n i N ρ) hN).2 x).2 hx
  obtain ⟨μ, hμ⟩ := lookup_some_of_mem hk
  rw [hfl]
  simp only [σN] at hμ ⊢
  rw [hμ]; rfl

omit M in
/-- `instance_step`'s renaming is the flattening's. -/
theorem extAll_instR {i : Instance} {n : Module} (hnd : (n.defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ n.vars ++ n.consts, c ∉ n.defs.map (·.1)) :
    extAll (instPre i ++ ·) (declR (n.vars ++ n.consts) (instInner i n)) n.defs = instR i n := by
  funext z
  by_cases hz : z ∈ n.defs.map (·.1)
  · have hzd : z ∉ n.vars ++ n.consts := fun h => hdisj z h hz
    rw [extAll_at hnd hz]
    have hc : (n.vars ++ n.consts).contains z = false := by simpa using hzd
    have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains z = true := by simp [hz]
    simp only [instR, instInner, hown, hc, ite_true, Bool.not_false, Bool.true_or]
  · rw [extAll_not hz]
    by_cases hzd : z ∈ n.vars ++ n.consts
    · have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains z = true := by
        simp only [List.contains_append, Bool.or_eq_true]; exact .inl (by simpa using hzd)
      simp only [declR, instR, hzd, hown, ite_true]
    · have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains z = false := by
        simp only [List.contains_append, Bool.or_eq_false_iff]
        exact ⟨by simpa using hzd, by simpa using hz⟩
      simp only [declR, instR, hzd, hown, ite_false, Bool.false_eq_true]

omit M in
theorem lookup_map_congr {α} {f : _root_.String → α} {l l' : List _root_.String} (h : ∀ z, z ∈ l ↔ z ∈ l')
    (y : _root_.String) : (l.map fun c => (c, f c)).lookup y = (l'.map fun c => (c, f c)).lookup y := by
  by_cases hy : y ∈ l
  · rw [lookup_map_self hy, lookup_map_self ((h y).1 hy)]
  · have k : ∀ l : List _root_.String, y ∉ l → y ∉ (l.map fun c => (c, f c)).map (·.1) := fun l hl => by
      rw [List.map_map]; simpa using hl
    rw [lookup_of_not_mem (k l hy), lookup_of_not_mem (k l' fun h' => hy ((h y).2 h'))]

omit M in
theorem instPre_kept {i : Instance} {c : _root_.String} (h : instKept i c = true) : instPre i = "" := by
  simp only [instKept, Bool.and_eq_true, String.isEmpty_iff] at h; exact h.1

omit M in
theorem instInner_kept {i : Instance} {n : Module} {c : _root_.String} (h : instKept i c = true) :
    instInner i n c = c := by
  simp [instInner, h, instPre_kept h]

omit M in
theorem instInner_subst {i : Instance} {n : Module} {c : _root_.String} (h : c ∈ n.vars ++ n.consts)
    (hk : instKept i c = false) :
    instInner i n c = (if (instPre i).isEmpty then i.module else instPre i) ++ "$" ++ c := by
  have : (n.vars ++ n.consts).contains c = true := by simpa using h
  simp only [instInner, this, hk, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]

/-- Right after an instance, without parameters, of a plain module: what
the draft defines and what the flattening does agree, but on the
flattening's names of the substitutions. -/
theorem inst_base {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {ρ : Scope U}
    (hp : i.params = []) (hN : Plain mods n N)
    (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hdefs : n'.defs = flatPlain mods n N) (hdecl : ∀ c, c ∈ declared mods n N ↔ c ∈ n'.vars ++ n'.consts)
    (har : ∀ v ∈ n'.vars ++ n'.consts, (n'.arities.lookup v).getD 0 = 0)
    (hlam : ∀ v ∈ n'.vars ++ n'.consts, ∀ qs b, instEs i v ≠ .lambda qs b)
    (hen : ∀ q ∈ n'.defs, q.2.2.enabledActs = [])
    (hdn : (n'.vars ++ n'.consts).Nodup) (hnd : (n'.defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ n'.vars ++ n'.consts, c ∉ n'.defs.map (·.1))
    (hcg : ∀ c ∈ n'.vars ++ n'.consts, ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x)
    (hkept : ∀ c ∈ n'.vars ++ n'.consts, instKept i c →
      c ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n') ∧
      ρ.lookup c = some (M.argMeaning ρ (instEs i c)))
    (hes : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ∀ z, Mentions z (instEs i c) →
      z ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    (harg : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·),
      M.argMeaning ρ (instEs i c) = .exp (M.den ρ (instEs i c)))
    (hrec : ∀ q ∈ n'.defs, ¬ Mentions q.1 q.2.2) (hl : Later n'.defs)
    (hm : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ n'.vars ++ n'.consts ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧
        ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ n'.defs, Untouched (instR i n') q.2.2.binders ∧ Untouched (instR i n') q.2.1 ∧
      ∀ z, Mentions z q.2.2 → instR i n' z = none → ∀ y, instR i n' y ≠ some z)
    (y : _root_.String) (hy : y ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')) :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i n')).lookup y := by
  rw [instanceDefs_simple hp har hlam hen]
  have hnd' : ((flatPlain mods n N).map (·.1)).Nodup := hdefs ▸ hnd
  by_cases hx : ∃ x ∈ n'.defs.map (·.1), y = instPre i ++ x
  · obtain ⟨x, hx, rfl⟩ := hx
    have hxf : x ∈ (flatPlain mods n N).map (·.1) := hdefs ▸ hx
    have hin : (((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine (List.Pairwise.sublist List.filter_sublist hdn).imp_of_mem fun {a b} ha hb hab e => hab ?_
      obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
      rw [instInner_subst ha1 (by simpa using ha2), instInner_subst hb1 (by simpa using hb2)] at e
      exact (String.append_right_inj _).mp e
    have hstep := instance_step (M := M) (ρ := ρ) (kp := instKept i) (g := (instPre i ++ ·))
      (imgc := instInner i n') (es := instEs i)
      hdn hin hnd hdisj
      (fun a _ b _ e => (String.append_right_inj _).mp e) hcg
      (fun c hc hk => ⟨instInner_kept hk, hkept c hc hk⟩)
      hes harg hrec hl hm (by rw [extAll_instR hnd hdisj]; exact hc) (by rw [extAll_instR hnd hdisj]; exact hq) x hx
    rw [extAll_instR hnd hdisj] at hstep
    rw [hstep]
    have hkey : instPre i ++ x ∈ (M.instEntries mods n i N ρ).map (·.1) := Decidable.byContradiction fun hc => by
      have h0 := lookup_of_not_mem hc
      rw [instEntries_lookup hp hN hs hnd' hxf] at h0
      have hk : x ∈ (M.scopeOf (M.σN mods n i N ρ) (flatPlain mods n N)).map (·.1) := by
        rw [scopeOf_names (M := M), List.mem_append, List.mem_reverse]; exact .inl hxf
      obtain ⟨_, ha⟩ := lookup_some_of_mem hk
      rw [ha] at h0; cases h0
    rw [lookup_app_mem hkey, instEntries_lookup hp hN hs hnd' hxf, ← hdefs]
    refine (scopeOf_agree_later (fun _ => True) n'.defs (fun z _ => ?_) (fun _ _ _ _ _ _ => .inl trivial) x
      (.inl trivial)).symm
    unfold σN
    rw [List.lookup_append, List.lookup_append, lookup_map_congr (l := declared mods n N) hdecl]
    rfl
  · have hnot : (M.instEntries mods n i N ρ).lookup y = none := by
      unfold instEntries
      refine lookup_prefix_not fun x hxl e => hx ⟨x, ?_, e⟩
      rw [List.mem_reverse, List.mem_eraseDups,
        List.filter_eq_self.2 fun q hq => by simpa using (defined_plain (M := M) hN).1 q hq] at hxl
      rw [hdefs]; exact ((defined_plain (M := M) hN).2 x).1 hxl
    rw [List.lookup_append, hnot, Option.none_or, scopeOf_lookup]
    rw [List.map_append, List.mem_append, not_or, List.map_map, List.map_map]
    refine ⟨fun h => hy ?_, fun h => hx ?_⟩
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨c, hc, e⟩
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 h; exact ⟨q.1, List.mem_map.2 ⟨q, hq, rfl⟩, e.symm⟩

/-- A module that extends only standard modules and has one instance,
named and without
parameters, of a plain module: its meaning is `sem`'s of its definitions
and the instance's flattened, as written. -/
theorem modSem_one {mods : List Module} {n : _root_.Nat} {m N n' : Module} {i : Instance} {κ : Scope U}
    (hme : ∀ x ∈ m.extends_, mods.find? (·.name == x) = none) (hmi : m.instances = [i]) (hia : i.after ≤ m.defs.length)
    (hfind : mods.find? (·.name == i.module) = some N)
    (hp : i.params = []) (hN : Plain mods n N)
    (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hdefs : n'.defs = flatPlain mods n N) (hdecl : ∀ c, c ∈ declared mods n N ↔ c ∈ (n'.vars ++ n'.consts))
    (har : ∀ v ∈ (n'.vars ++ n'.consts), (n'.arities.lookup v).getD 0 = 0)
    (hlam : ∀ v ∈ (n'.vars ++ n'.consts), ∀ qs b, instEs i v ≠ .lambda qs b)
    (hen : ∀ q ∈ n'.defs, q.2.2.enabledActs = [])
    (hdn : (n'.vars ++ n'.consts).Nodup) (hnd : (n'.defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ (n'.vars ++ n'.consts), c ∉ n'.defs.map (·.1))
    (hcg : ∀ c ∈ (n'.vars ++ n'.consts), ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x)
    (hkept : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c →
      c ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n') ∧ (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)).lookup c = some (M.argMeaning (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)) (instEs i c)))
    (hes : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ∀ z, Mentions z (instEs i c) → z ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    (harg : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·),
      M.argMeaning (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)) (instEs i c) = .exp (M.den (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)) (instEs i c)))
    (hrec : ∀ q ∈ n'.defs, ¬ Mentions q.1 q.2.2) (hl : Later n'.defs)
    (hm : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ (n'.vars ++ n'.consts) ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧
        (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)).lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ n'.defs, Untouched (instR i n') q.2.2.binders ∧ Untouched (instR i n') q.2.1 ∧
      ∀ z, Mentions z q.2.2 → instR i n' z = none → ∀ y, instR i n' y ≠ some z)
    (hfree : ∀ q ∈ m.defs.drop i.after, ∀ y, Mentions y q.2.2 → y ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    (e : Expr) (he : ∀ y, Mentions y e → y ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')) :
    M.modSem mods (n + 1) m κ e = M.sem κ (m.defs.take i.after ++ instanceDefs i n' ++ m.defs.drop i.after) e := by
  unfold modSem sem
  have hext : M.extOf mods n m (κ ++ M.preludeScope) = [] := foldl_same fun ρ x hx => by simp [hme x hx]
  rw [List.append_assoc, defined_one hmi hia hfind, hext, List.nil_append, scopeOf_append, scopeOf_append]
  refine den_agree e fun y hy => scopeOf_agree_later (fun y => y ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    _ (fun y hy => inst_base hp hN hs hdefs hdecl har hlam hen hdn hnd hdisj hcg hkept hes harg hrec hl hm hc hq y hy)
    (fun pre q post h y hy => .inl (hfree q (by rw [h]; simp) y hy)) y (.inl (he y hy))

omit M in
theorem forIn_same {ε σ} {xs : List _root_.String} {body : _root_.String → σ → Except ε (ForInStep σ)}
    (hb : ∀ x ∈ xs, ∀ s, body x s = .ok (.yield s)) : ∀ {s out}, forIn xs s body = .ok out → out = s := by
  induction xs with
  | nil => intro s out h; cases h; rfl
  | cons x xs ih =>
    intro s out h
    rw [List.forIn_cons, hb x (.head _) s] at h
    exact ih (fun y hy => hb y (.tail _ hy)) h

omit M in
/-- A module that extends only standard modules and has no instance,
flattened: its constants, variables and arities as they are. -/
theorem flatten_leaf {mods : List Module} {k : _root_.Nat} {N fN : Module}
    (he : ∀ x ∈ N.extends_, mods.find? (·.name == x) = none)
    (hi : N.instances = []) (h : flattenParts mods N [] (k + 1) = .ok fN) :
    fN.consts = N.consts ∧ fN.vars = N.vars ∧ fN.arities = N.arities := by
  unfold flattenParts at h
  simp only [List.forIn_nil, pure, Except.pure, hi] at h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨out, hf, h⟩ := ok_bind h
  obtain ⟨out', ho, h⟩ := ok_bind h
  cases ho
  cases h
  rw [forIn_same (fun x hx s => by simp [he x hx]) hf]
  simp

omit M in
/-- A module that extends only standard modules and has one instance,
flattened: the
instance's definitions, then its own. -/
theorem flatten_one {mods : List Module} {k : _root_.Nat} {m fm N : Module} {i : Instance}
    (he : ∀ x ∈ m.extends_, mods.find? (·.name == x) = none)
    (hi : m.instances = [i]) (hfind : mods.find? (·.name == i.module) = some N)
    (hc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (h : flattenParts mods m [] (k + 1) = .ok fm) :
    ∃ fN, flattenParts mods N [] k = .ok fN ∧ fm.defs = instanceDefs i (hideLocals fN) ++ m.defs := by
  unfold flattenParts at h
  simp only [List.forIn_nil, pure, Except.pure, hi, List.forIn_cons, hfind] at h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨s0, hs0, h⟩ := ok_bind h
  cases forIn_same (fun x hx s => by simp [he x hx]) hs0
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at h
  obtain ⟨s1, hs1, h⟩ := ok_bind h
  obtain ⟨st, hst, hs1⟩ := ok_bind hs1
  obtain ⟨fN, hfN, hst⟩ := ok_bind hst
  cases hst
  cases hs1
  cases h
  refine ⟨fN, hfN, ?_⟩
  simp only [List.nil_append, List.contains_nil, Bool.not_false, ite_true]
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

/-- A module that extends only standard modules and has one instance
`I == INSTANCE N WITH c <- e` or `INSTANCE N WITH c <- e`, of a module
`N` that extends only
standard modules and has no instance, no `ENABLED` and no recursive
definition, its constants of arity 0 and each `e` not an operator: its
meaning, `modSem`'s, is `sem`'s of the definitions `ref` flattens it to. -/
theorem flatten_instance {mods : List Module} {k : _root_.Nat} {m fm N : Module} {i : Instance} {κ : Scope U}
    (hfl : flattenParts mods m [] (k + 2) = .ok fm)
    (hme : ∀ x ∈ m.extends_, mods.find? (·.name == x) = none) (hmi : m.instances = [i]) (hia : i.after ≤ m.defs.length)
    (hmc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses)
    (hfind : mods.find? (·.name == i.module) = some N) (hN : Plain mods (k + 1) N)
    (hNe : ∀ x ∈ N.extends_, mods.find? (·.name == x) = none)
    (hp : i.params = [])
    (har : ∀ v ∈ (N.vars ++ N.consts), (N.arities.lookup v).getD 0 = 0)
    (hlam : ∀ v ∈ (N.vars ++ N.consts), ∀ qs b, instEs i v ≠ .lambda qs b)
    (hen : ∀ q ∈ N.defs, q.2.2.enabledActs = [])
    (hdn : (N.vars ++ N.consts).Nodup)
    (hdisj : ∀ c ∈ (N.vars ++ N.consts), c ∉ N.defs.map (·.1))
    (hcg : ∀ c ∈ (N.vars ++ N.consts), ∀ x ∈ N.defs.map (·.1), instInner i N c ≠ instPre i ++ x)
    (hkept : ∀ c ∈ (N.vars ++ N.consts), instKept i c →
      c ∉ ((N.vars ++ N.consts).filter (!instKept i ·)).map (instInner i N) ∧ (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)).lookup c = some (M.argMeaning (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)) (instEs i c)))
    (hes : ∀ c ∈ (N.vars ++ N.consts).filter (!instKept i ·), ∀ z, Mentions z (instEs i c) → z ∉ ((N.vars ++ N.consts).filter (!instKept i ·)).map (instInner i N))
    (harg : ∀ c ∈ (N.vars ++ N.consts).filter (!instKept i ·),
      M.argMeaning (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)) (instEs i c) = .exp (M.den (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)) (instEs i c)))
    (hrec : ∀ q ∈ N.defs, ¬ Mentions q.1 q.2.2) (hl : Later N.defs)
    (hm : ∀ pre q post, N.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ (N.vars ++ N.consts) ∨ (y ∉ (N.vars ++ N.consts).map (instInner i N) ∧
        (M.scopeOf (κ ++ M.preludeScope) (m.defs.take i.after)).lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (instR i N) ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ N.defs, Untouched (instR i N) q.2.2.binders ∧ Untouched (instR i N) q.2.1 ∧
      ∀ z, Mentions z q.2.2 → instR i N z = none → ∀ y, instR i N y ≠ some z)
    (hfree : ∀ q ∈ m.defs.drop i.after, ∀ y, Mentions y q.2.2 → y ∉ ((N.vars ++ N.consts).filter (!instKept i ·)).map (instInner i N))
    (hnd : (fm.defs.map (·.1)).Nodup)
    (hlw : Later (m.defs.take i.after ++ instanceDefs i N ++ m.defs.drop i.after)) (hlf : Later fm.defs)
    (hsw : M.Solvable (κ ++ M.preludeScope) (m.defs.take i.after ++ instanceDefs i N ++ m.defs.drop i.after))
    (hsf : M.Solvable (κ ++ M.preludeScope) fm.defs)
    (e : Expr) (he : ∀ y, Mentions y e → y ∉ ((N.vars ++ N.consts).filter (!instKept i ·)).map (instInner i N)) :
    M.modSem mods (k + 2) m κ e = M.sem κ fm.defs e := by
  obtain ⟨fN, hfN, hfm⟩ := flatten_one hme hmi hfind hmc hfl
  obtain ⟨hcs, hvs, has⟩ := flatten_leaf hNe hN.1 hfN
  obtain ⟨hfd, hfl'⟩ := flatten_plain hN hfN
  obtain ⟨hnd', -⟩ := hideLocals_plain hfl'
  have hflat : flatPlain mods (k + 1) N = N.defs := by
    rw [flatPlain, List.flatMap_eq_nil_iff.2 fun x hx => by simp [hNe x hx], List.nil_append]
  -- the flattened `N` is `N`, as far as an instance of it goes
  have hv : (hideLocals fN).vars ++ (hideLocals fN).consts = N.vars ++ N.consts := by
    show fN.vars ++ fN.consts = _; rw [hcs, hvs]
  have hd : (hideLocals fN).defs = N.defs := by rw [hnd', hfd, hflat]
  have ha : (hideLocals fN).arities = N.arities := has
  have hR : instR i (hideLocals fN) = instR i N := by
    funext z; simp only [instR, instInner, hv, hd]
  have hIn : instInner i (hideLocals fN) = instInner i N := by
    funext z; simp only [instInner, hv]
  have hI : instanceDefs i (hideLocals fN) = instanceDefs i N := by
    rw [instanceDefs_simple hp (hv ▸ ha ▸ har) (hv ▸ hlam) (hd ▸ hen), instanceDefs_simple hp har hlam hen,
      hv, hd, hR, hIn]
  rw [hI] at hfm
  have hNn : (N.defs.map (·.1)).Nodup := by
    rw [hfm, instanceDefs_simple hp har hlam hen, List.map_append, List.map_append] at hnd
    have h2 := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1
    have h3 : ((N.defs.map (·.1)).map fun x => instPre i ++ x).Nodup := by
      rw [List.map_map] at h2 ⊢; exact h2
    exact List.Pairwise.of_map _ (fun a b h e => h (by rw [e])) h3
  have hw := modSem_one (M := M) (n' := hideLocals fN) (κ := κ) hme hmi hia hfind hp hN
    (by
      refine ⟨fun q hq y _ hy => ?_, fun x hx e he => by rw [hNe x hx] at he; cases he⟩
      rw [hflat] at hy ⊢; exact hy)
    (by rw [hd, hflat])
    (fun c => by
      rw [hv, declared, List.flatMap_eq_nil_iff.2 fun x hx => by simp [hNe x hx]]; simp [or_comm])
    (by simpa only [hv, ha] using har) (by simpa only [hv] using hlam) (by simpa only [hd] using hen)
    (by simpa only [hv] using hdn) (by rw [hd]; exact hNn) (by simpa only [hv, hd] using hdisj)
    (by simpa only [hv, hd, hIn] using hcg) (by simpa only [hv, hIn] using hkept) (by simpa only [hv, hIn] using hes)
    (by simpa only [hv] using harg) (by simpa only [hd] using hrec) (by simpa only [hd] using hl)
    (by simpa only [hv, hd, hIn] using hm) (by simpa only [hR] using hc) (by simpa only [hR, hd] using hq)
    (by simpa only [hv, hIn] using hfree) e (by simpa only [hv, hIn] using he)
  rw [hw, hI, hfm]
  have hperm : (m.defs.take i.after ++ instanceDefs i N ++ m.defs.drop i.after).Perm (instanceDefs i N ++ m.defs) := by
    rw [List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).trans (by rw [List.take_append_drop])
  rw [hfm] at hnd hlf hsf
  exact sem_reorder ((hperm.map _).nodup_iff.2 hnd) hnd (fun q => hperm.mem_iff) hlw hlf hsw hsf e

end Ref.Spec.Model
