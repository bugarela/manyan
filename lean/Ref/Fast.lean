import Ref.Sem

/-!
# The evaluator `ref` runs

`tieFast` is `tie` (`Ref/Sem.lean`), but it evaluates a side of `/\`,
`\/`, `=>`, `[A]_v` or `<<A>>_v`, or a member of a quantifier's or
`ENABLED`'s set, only where the ones before it do not decide the answer.
`tie_fast` proves the two equal, and as `@[csimp]` makes the compiled
`ref` run `tieFast` wherever `tie` is called after this module: every
proof is about `tie`, and stays true of what runs.
-/

namespace Ref

/-- `anyOf (l.map (· ()))`, running each member only where the ones before
it do not make it `TRUE`. -/
def anyOfL : List (Unit → M Bool) → M Bool
  | [] => pure false
  | t :: rest => match t () with
    | .ok true => pure true
    | .ok false => anyOfL rest
    | .error e => match anyOfL rest with
      | .ok true => pure true
      | .error (.unknown why) => .error (.unknown why)
      | _ => .error e

theorem anyOfL_map {α} (f : α → M Bool) (l : List α) :
    anyOfL (l.map fun a _ => f a) = anyOf (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, anyOfL, ih]
    rcases f a with e | _ | _ <;> rfl

/-- `connective o x (y ())`, running `y` only where `x` does not decide it. -/
def connectiveL (o : String) (x : M Bool) (y : Unit → M Bool) : M Bool :=
  if o == "/\\" then match x with
    | .ok false => .ok false
    | _ => connective o x (y ())
  else if o == "\\/" then match x with
    | .ok true => .ok true
    | _ => connective o x (y ())
  else match x with
    | .ok false => .ok true
    | _ => connective o x (y ())

theorem connectiveL_eq (o : String) (x y : M Bool) : connectiveL o x (fun _ => y) = connective o x y := by
  unfold connectiveL connective
  cases (o == "/\\") <;> cases (o == "\\/") <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rcases x with e | _ | _ <;> rfl


namespace Ctx
variable (c : Ctx)

/-- `binder`, a quantifier over an enumerated set stopping at the member
that decides it. -/
def binderF (σ : St) (ρ : Env) (b : Binder) (x : String) (S : Val) (body : Expr) : M Val :=
  match b, S with
  | .all, .set l => .bool <$> boolean ((! ·) <$>
      anyOfL (l.map fun v _ => (! ·) <$> (c.ev σ ((x, .val v) :: ρ) body >>= asBool)))
  | .ex, .set l => .bool <$> boolean (anyOfL (l.map fun v _ => c.ev σ ((x, .val v) :: ρ) body >>= asBool))
  | _, _ => c.binder σ ρ b x S body

theorem binderF_eq : c.binderF = c.binder := by
  funext σ ρ b x S body
  unfold binderF
  split
  · simp only [binder, allOf, anyOfL_map, List.map_map]; rfl
  · simp only [binder, anyOfL_map]
  · rfl

/-- `op`, a connective's second side and `ENABLED`'s states run lazily. -/
def opF (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  match args with
  | [a, v] =>
    if (c.lookup ρ o).isNone then
      if o == "[A]_" then match c.unchanged σ ρ v with
        | .ok true => .ok (.bool true)
        | u => .bool <$> connective "\\/" (c.ev σ ρ a >>= asBool) u
      else if o == "<<A>>_" then .bool <$>
        connectiveL "/\\" (c.ev σ ρ a >>= asBool) fun _ => (! ·) <$> c.unchanged σ ρ v
      else if o == "/\\" || o == "\\/" || o == "=>" then .bool <$>
        connectiveL o (c.ev σ ρ a >>= asBool) fun _ => c.ev σ ρ v >>= asBool
      else c.op σ ρ o args
    else c.op σ ρ o args
  | [e] =>
    if (c.lookup ρ o).isNone && o == "ENABLED" && !σ.primed then
      match c.w.states with
      | some ts => if e.marked then c.op σ ρ o args else
        .bool <$> anyOfL (ts.map fun t _ => c.ev (.mk σ.cur (some t) false) ρ e >>= asBool)
      | none => c.op σ ρ o args
    else c.op σ ρ o args
  | _ => c.op σ ρ o args

theorem opF_eq : c.opF = c.op := by
  funext σ ρ o args
  unfold opF
  split
  · next a v =>
    cases hl : c.lookup ρ o with
    | some d => simp
    | none =>
      simp only [Option.isNone_none, ite_true]
      by_cases h1 : o = "[A]_"
      · subst h1
        simp only [op, hl]
        rcases c.unchanged σ ρ v with e | _ | _ <;> try rfl
        rcases c.ev σ ρ a >>= asBool with e | _ | _ <;> rfl
      by_cases h2 : o = "<<A>>_"
      · subst h2; simp [op, hl, connectiveL_eq]
      by_cases h3 : o = "/\\" ∨ o = "\\/" ∨ o = "=>"
      · rcases h3 with rfl | rfl | rfl <;> simp [op, hl, connectiveL_eq]
      · simp only [beq_iff_eq, h1, h2, ite_false]
        simp only [not_or] at h3
        simp [h3.1, h3.2.1, h3.2.2]
  · next e =>
    split
    · next h =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hl, rfl⟩, hp⟩ := h
      split
      · next ts hts =>
        split
        · rfl
        · next hm => simp [op, hl, hp, hts, hm, anyOfL_map]
      · rfl
    · rfl
  · rfl

/-- `eval`, through `opF` and `binderF`. -/
def evalF (σ : St) (ρ : Env) : Expr → M Val
  | .op o args => c.opF σ ρ o args
  | .bind b x s body => do c.binderF σ ρ b x (← c.ev σ ρ s >>= c.force) body
  | e => c.eval σ ρ e

theorem evalF_eq : c.evalF = c.eval := by
  funext σ ρ e
  cases e <;> simp [evalF, eval, opF_eq, binderF_eq]

end Ctx

/-- `tie`, evaluating through `evalF`. -/
def tieFast (O : Oracle) (w : World) : Nat → Ctx
  | 0 =>
    let deep {α} : M α := unknown "an expression nested too deep"
    { O, w, ev := fun _ _ _ => deep, mem := fun _ _ => deep, eq := fun _ _ => deep, app := fun _ _ => deep }
  | n + 1 =>
    let c := tieFast O w n
    { O, w, ev := fun σ ρ e => Val.canon <$> c.evalF σ ρ e, mem := c.member, eq := c.equal, app := c.apply }

@[csimp] theorem tie_fast : @tie = @tieFast := by
  funext O w n
  induction n with
  | zero => rfl
  | succ n ih => simp only [tie, tieFast, ih, Ctx.evalF_eq]

end Ref
