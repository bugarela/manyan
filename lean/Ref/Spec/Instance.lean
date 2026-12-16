import Ref.Spec.Den

/-!
# What a module means, its instances too

A module means its definitions, each in the scope of what is before it
as written: the definitions the modules it extends export, then its own
definitions and instances, in order (`Module.units`). An instance
`I(p) == INSTANCE N WITH c <- e` defines, for each definition `D(q)` `N`
exports, `I!D(p, q)`: `D` as `N` means it where each constant and
variable `c` of `N` means what `e` means here (by default, what `c`
does), `p` what `I` is given, and the prelude's operators theirs.
Substitution is of meanings, not of text, so the primes and `ENABLED`
inside `D` read `e` at the moment they make: `(I!A)'` and `ENABLED I!A`
are as Specifying Systems §17.8 has them. A `LOCAL` definition or instance is not exported. A module not in
`mods` is a standard one, whose operators are the prelude's.
-/

namespace Ref.Spec
namespace Model
variable {U : Type u} (M : Model U)

/-- A module's definitions and instances, as written. -/
def units (m : Module) : List ((_root_.String × List _root_.String × Expr) ⊕ Instance) :=
  (List.range (m.defs.length + 1)).flatMap fun k =>
    (m.instances.filter (·.after == k)).map .inr ++ (m.defs[k]?.map .inl).toList

/-- The constants and variables module `m` declares, and those the modules
it extends do: what an instance of it substitutes. -/
def declared (mods : List Module) : _root_.Nat → Module → List _root_.String
  | 0, _ => []
  | n + 1, m => m.extends_.flatMap (fun x => match mods.find? (·.name == x) with
      | some e => declared mods n e
      | none => []) ++ m.consts ++ m.vars

/-- What a name, or an operator argument, means where `ρ` is in scope. -/
noncomputable def argMeaning (ρ : Scope U) (e : Expr) : Meaning U :=
  match M.denArgs ρ [e] with
  | [.op f] => .op fun as => f (as.map (Arg.toExp M))
  | [.exp d] => .exp d
  | _ => .exp (M.den ρ e)

/-- `mean` (a meaning of `D(q)`) under the instance's parameters: an
operator of `p ++ q` where `p` is not empty. -/
noncomputable def withParams (ps : List _root_.String) (ρ : Scope U) (mean : Scope U → Meaning U) : Meaning U :=
  if ps.isEmpty then mean ρ
  else .op fun as => match mean (M.bindParams ps (as.take ps.length) ++ ρ) with
    | .op f => f (as.drop ps.length)
    | .exp e => e

/-- What module `m` of `mods` defines where `σ` gives its constants and
variables their meanings: each name with its meaning, the latest first,
and whether `m` exports it. `n` bounds how deep modules nest. -/
noncomputable def defined (mods : List Module) : _root_.Nat → Module → Scope U → List (Bool × _root_.String × Meaning U)
  | 0, _, _ => []
  | n + 1, m, σ =>
    let ext : Scope U := m.extends_.foldl (fun ρ x => match mods.find? (·.name == x) with
      | some e => ρ ++ ((defined mods n e σ).filter (·.1)).map (·.2)
      | none => ρ) []
    (units m).foldl (fun out u =>
      let ρ := out.map (·.2) ++ ext ++ σ
      match u with
      | .inl (x, ps, d) =>
        (!m.locals.contains x, x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: out
      | .inr i => match mods.find? (·.name == i.module) with
        | none => out
        | some N =>
          let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
            (c, M.argMeaning ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
          let pre := if i.name.isEmpty then "" else i.name ++ "!"
          let names := (((defined mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
          let seen := out.map (·.2.1) ++ ext.map (·.1)
          (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
            (((defined mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))) ++ out)
      [] ++ ext.map ((true, ·))

/-- The meaning of `e` in module `m` of `mods`, its constants given by
`κ` (the configuration's values): `sem`'s, of the module as written. -/
noncomputable def modSem (mods : List Module) (n : _root_.Nat) (m : Module) (κ : Scope U) (e : Expr) : Exp U :=
  M.den ((M.defined mods n m (κ ++ M.preludeScope)).map (·.2) ++ κ ++ M.preludeScope) e

theorem range_flatMap {α β} (l : List α) (f : α → β) :
    ∀ k, (List.range k).flatMap (fun i => (l[i]?.map f).toList) = (l.take k).map f
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, range_flatMap l f k, List.take_add_one, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    cases l[k]? <;> rfl

theorem units_plain {m : Module} (h : m.instances = []) : units m = m.defs.map .inl := by
  unfold units
  rw [h]
  simp only [List.filter_nil, List.map_nil, List.nil_append]
  rw [range_flatMap m.defs Sum.inl (m.defs.length + 1), List.take_of_length_le (by simp)]

omit M in
theorem fold_inl {α β γ δ : Type _} {F : List (α × β) → (γ ⊕ δ) → List (α × β)} {G : List β → γ → List β}
    (σ : List β) (hF : ∀ out q, (F out (.inl q)).map (·.2) ++ σ = G (out.map (·.2) ++ σ) q) :
    ∀ (l : List γ) out, ((l.map .inl).foldl F out).map (·.2) ++ σ = l.foldl G (out.map (·.2) ++ σ)
  | [], _ => rfl
  | q :: l, out => by rw [List.map_cons, List.foldl_cons, fold_inl σ hF l, hF, List.foldl_cons]

/-- Of a module with neither `EXTENDS` nor `INSTANCE`, the meaning is
`sem`'s, of its definitions as written. -/
theorem modSem_plain {mods : List Module} {n : _root_.Nat} {m : Module} (hi : m.instances = []) (he : m.extends_ = [])
    (κ : Scope U) (e : Expr) : M.modSem mods (n + 1) m κ e = M.sem κ m.defs e := by
  unfold modSem sem scopeOf
  simp only [defined, he, List.foldl_nil, List.map_nil, List.append_nil, units_plain hi, List.append_assoc]
  congr 1
  exact fold_inl _ (fun out q => by obtain ⟨x, ps, d⟩ := q; rfl) m.defs []

end Model
end Ref.Spec
