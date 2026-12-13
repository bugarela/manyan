import Ref.Canon
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# The evaluator `ref` runs

`tieFast` is `tie` (`Ref/Sem.lean`), but it evaluates a side of `/\`,
`\/`, `=>` or `<<A>>_v`, or a member of a quantifier's or `ENABLED`'s
set, only where the ones before it do not decide the answer, and the `A`
of `[A]_v` only where `UNCHANGED v` is not `TRUE`; it sorts only a value
not in order, comparing two values in place, there and in sorting
(`canonV`, which `canon_fast` makes what `Val.canon` runs); and it looks a name up
once, the world's definitions in a table built once, and a built-in
operator in a set; and it reads `v \in S`, `S` an enumerated set of
Booleans, numbers, strings or model values of `v`'s kind, with `==` up
to the first element equal to `v`. `tie_fast` proves the two equal, and as
`@[csimp]` makes the compiled `ref` run `tieFast` wherever `tie` is called
after this module: every proof is about `tie`, and stays true of what runs.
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

/-! ## Values already in order -/

/-- `Before x y`, decided. -/
def before (x y : List Int) : Bool := decide (x ≤ y) && (x != y || x == [6])

theorem before_iff {x y : List Int} : before x y = true ↔ Before x y := by
  unfold before Before
  by_cases h : x = y <;> simp [h]

theorem before_trans {x y z : List Int} (h1 : Before x y) (h2 : Before y z) : Before x z := by
  refine ⟨List.le_trans h1.1 h2.1, fun e => h1.2 ?_⟩
  subst e
  exact List.le_antisymm h1.1 h2.1

/-! ## Codes compared without building them -/

/-- The order of `Val.enc`'s first code, the kind of a value. -/
def Val.kind : Val → Int
  | .bool _ => 0 | .int _ => 1 | .str _ => 2 | .model _ => 3 | .set _ => 4 | .fcn _ => 5 | .lazy _ => 6

/-- The order of two strings' character codes, each followed by -1. -/
def cmpChars : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: x, d :: y => match compare (c.toNat : Int) d.toNat with
    | .eq => cmpChars x y
    | o => o

/-- `cmpChars` of two strings' characters, by the runtime's comparison
of the strings, without listing them. -/
def cmpStr (x y : String) : Ordering := if x == y then .eq else if x < y then .lt else .gt

theorem cmpChars_eq : ∀ x y : List Char, cmpChars x y = if x = y then .eq else if x < y then .lt else .gt
  | [], [] => rfl
  | [], d :: y => by simp [cmpChars, List.nil_lt_cons]
  | c :: x, [] => by simp [cmpChars, List.not_lt_nil]
  | c :: x, d :: y => by
    have ih := cmpChars_eq x y
    have hlt : c < d ↔ (c.toNat : Int) < d.toNat := by
      rw [Char.lt_def, UInt32.lt_iff_toNat_lt]
      show _ < _ ↔ ((c.val.toNat : Nat) : Int) < ((d.val.toNat : Nat) : Int); omega
    have heq : c = d ↔ (c.toNat : Int) = d.toNat := by rw [← Char.toNat_inj]; omega
    simp only [cmpChars, compare, compareOfLessAndEq, List.cons.injEq, List.cons_lt_cons_iff]
    by_cases h : (c.toNat : Int) < d.toNat
    · have : c ≠ d := fun e => by subst e; omega
      simp [h, hlt.2 h, this]
    · by_cases e : (c.toNat : Int) = d.toNat
      · have e' := heq.2 e; subst e'
        simp [ih]
      · have h1 : ¬ c < d := fun x => h (hlt.1 x)
        have h2 : ¬ c = d := fun x => e (heq.1 x)
        simp [h, e, h1, h2]

theorem cmpStr_eq (x y : String) : cmpStr x y = cmpChars x.toList y.toList := by
  rw [cmpChars_eq]
  simp only [cmpStr, beq_iff_eq, ← String.toList_inj]
  rfl

mutual
/-- The order of `Val.enc` of two values with nothing kept unevaluated,
without building it. -/
def Val.cmp : Val → Val → Ordering
  | .bool x, .bool y => compare (if x then (1 : Int) else 0) (if y then 1 else 0)
  | .int x, .int y => compare x y
  | .str x, .str y => cmpStr x y
  | .model x, .model y => cmpStr x y
  | .set l, .set m => cmpSets l m
  | .fcn g, .fcn h => cmpFcns g h
  | a, b => compare a.kind b.kind
termination_by a b => sizeOf a + sizeOf b
def cmpSets : List Val → List Val → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: l, b :: m => match Val.cmp a b with
    | .eq => cmpSets l m
    | o => o
termination_by l m => sizeOf l + sizeOf m
def cmpFcns : List (Val × Val) → List (Val × Val) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (a, x) :: g, (b, y) :: h => match Val.cmp a b with
    | .eq => match Val.cmp x y with
      | .eq => cmpFcns g h
      | o => o
    | o => o
termination_by g h => sizeOf g + sizeOf h
end

/-- What an `Ordering` of two codes says, whatever follows each. -/
def Ord3 (o : Ordering) (x y : List Int) : Prop :=
  match o with
  | .lt => ∀ r s, x ++ r < y ++ s
  | .eq => x = y
  | .gt => ∀ r s, y ++ s < x ++ r

theorem ord3_int {x y : Int} : Ord3 (compare x y) [x] [y] := by
  by_cases h : x < y
  · simp only [compare, compareOfLessAndEq, h, ite_true, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl h)
  · by_cases e : x = y
    · subst e; simp [compare, compareOfLessAndEq, Ord3]
    · simp only [compare, compareOfLessAndEq, h, e, ite_false, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_cons {t : Int} {o : Ordering} {x y : List Int} (h : Ord3 o x y) : Ord3 o (t :: x) (t :: y) := by
  cases o <;> simp only [Ord3] at h ⊢
  · intro r s; exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, h r s⟩)
  · rw [h]
  · intro r s; exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, h r s⟩)

theorem ord3_append {o : Ordering} {x y : List Int} (t : List Int) (h : Ord3 o x y) : Ord3 o (t ++ x) (t ++ y) := by
  induction t with
  | nil => simpa using h
  | cons a t ih => simpa using ord3_cons (t := a) ih

/-- Each code is one `Ord3` relates. -/
def chars (x : List Char) : List Int := x.map fun ch => (ch.toNat : Int)

theorem ord3_chars : ∀ x y : List Char, ∃ o, cmpChars x y = o ∧
    Ord3 o (chars x ++ [-1]) (chars y ++ [-1])
  | [], [] => ⟨.eq, rfl, rfl⟩
  | [], d :: y => ⟨.lt, rfl, fun r s => by
      simp only [chars, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
      exact List.cons_lt_cons_iff.2 (.inl (by omega))⟩
  | c :: x, [] => ⟨.gt, rfl, fun r s => by
      simp only [chars, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
      exact List.cons_lt_cons_iff.2 (.inl (by omega))⟩
  | c :: x, d :: y => by
    obtain ⟨o, ho, hr⟩ := ord3_chars x y
    by_cases h : (c.toNat : Int) < d.toNat
    · refine ⟨.lt, by simp [cmpChars, compare, compareOfLessAndEq, h], fun r s => ?_⟩
      simp only [chars, List.map_cons, List.cons_append]; exact List.cons_lt_cons_iff.2 (.inl h)
    · by_cases e : (c.toNat : Int) = d.toNat
      · have e' : c = d := Char.toNat_inj.mp (by omega)
        subst e'
        refine ⟨o, by simp [cmpChars, compare, compareOfLessAndEq, ho], ?_⟩
        simpa [chars] using ord3_cons (t := (c.toNat : Int)) hr
      · refine ⟨.gt, by simp [cmpChars, compare, compareOfLessAndEq, h, e], fun r s => ?_⟩
        simp only [chars, List.map_cons, List.cons_append]; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_seq {o o' : Ordering} {x y r' s' : List Int} (h : Ord3 o x y) (h' : Ord3 o' r' s') :
    Ord3 (o.then o') (x ++ r') (y ++ s') := by
  cases o <;> simp only [Ord3] at h ⊢
  · intro r s; simpa only [List.append_assoc] using h (r' ++ r) (s' ++ s)
  · subst h; exact ord3_append x h'
  · intro r s; simpa only [List.append_assoc] using h (r' ++ r) (s' ++ s)

theorem enc_kind : ∀ v : Val, ∃ r, v.enc = v.kind :: r := by
  intro v; cases v <;> rw [Val.enc] <;> exact ⟨_, rfl⟩

theorem ord3_kind {a b : Val} (h : a.kind ≠ b.kind) : Ord3 (compare a.kind b.kind) a.enc b.enc := by
  obtain ⟨ra, ea⟩ := enc_kind a
  obtain ⟨rb, eb⟩ := enc_kind b
  rw [ea, eb]
  by_cases hl : a.kind < b.kind
  · simp only [compare, compareOfLessAndEq, hl, ite_true, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl hl)
  · simp only [compare, compareOfLessAndEq, hl, h, ite_false, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_nil {b : Val} {x : List Int} (hb : b.ground) : Ord3 .lt [-1] (b.enc ++ x) := by
  obtain ⟨t, u, e, ht, -⟩ := enc_cons b hb
  rw [e]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_nil' {a : Val} {x : List Int} (ha : a.ground) : Ord3 .gt (a.enc ++ x) [-1] := by
  obtain ⟨t, u, e, ht, -⟩ := enc_cons a ha
  rw [e]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_cmp_n : ∀ n,
    (∀ a b : Val, sizeOf a + sizeOf b < n → a.ground → b.ground → Ord3 (a.cmp b) a.enc b.enc) ∧
    (∀ l m : List Val, sizeOf l + sizeOf m < n → (∀ a ∈ l, a.ground) → (∀ b ∈ m, b.ground) →
      Ord3 (cmpSets l m) ((l.map Val.enc).flatten ++ [-1]) ((m.map Val.enc).flatten ++ [-1])) ∧
    (∀ g h : List (Val × Val), sizeOf g + sizeOf h < n → (∀ p ∈ g, p.1.ground ∧ p.2.ground) →
      (∀ p ∈ h, p.1.ground ∧ p.2.ground) →
      Ord3 (cmpFcns g h) ((g.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1])
        ((h.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1]))
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨iv, il, ifn⟩ := ord3_cmp_n n
    refine ⟨fun a b hn ga gb => ?_, fun l m hn gl gm => ?_, fun g h hn gg gh => ?_⟩
    · cases a <;> cases b
      all_goals try (simp [Val.ground] at ga; done)
      all_goals try (simp [Val.ground] at gb; done)
      all_goals try (simp only [Val.cmp]; exact ord3_kind (by simp [Val.kind]))
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc]; exact ord3_cons ord3_int
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc]; exact ord3_cons ord3_int
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc, cmpStr_eq]
        obtain ⟨o, ho, h⟩ := ord3_chars x.toList y.toList
        rw [ho]; simpa [chars] using ord3_cons (t := 2) h
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc, cmpStr_eq]
        obtain ⟨o, ho, h⟩ := ord3_chars x.toList y.toList
        rw [ho]; simpa [chars] using ord3_cons (t := 3) h
      · rename_i x y; simp only [Val.cmp]; rw [enc_set, enc_set]
        exact ord3_cons (il x y (by simp at hn; omega) ((ground_set x).1 ga) ((ground_set y).1 gb))
      · rename_i x y; simp only [Val.cmp]; rw [enc_fcn, enc_fcn]
        exact ord3_cons (ifn x y (by simp at hn; omega) ((ground_fcn x).1 ga) ((ground_fcn y).1 gb))
    · cases l <;> cases m
      · rw [cmpSets]; rfl
      · rename_i b m; rw [cmpSets]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil (x := (m.map Val.enc).flatten ++ [-1]) (gm b (.head _))
      · rename_i a l; rw [cmpSets]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil' (x := (l.map Val.enc).flatten ++ [-1]) (gl a (.head _))
      · rename_i a l b m
        simp only [List.cons.sizeOf_spec] at hn
        have h := ord3_seq (iv a b (by omega) (gl a (.head _)) (gm b (.head _)))
          (il l m (by omega) (fun a h => gl a (.tail _ h)) (fun b h => gm b (.tail _ h)))
        have e : cmpSets (a :: l) (b :: m) = (a.cmp b).then (cmpSets l m) := by
          rw [cmpSets]; cases a.cmp b <;> rfl
        rw [e]; simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using h
    · cases g <;> cases h
      · rw [cmpFcns]; rfl
      · rename_i q h; rw [cmpFcns]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil (x := q.2.enc ++ ((h.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1])) (gh q (.head _)).1
      · rename_i p g; rw [cmpFcns]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil' (x := p.2.enc ++ ((g.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1])) (gg p (.head _)).1
      · rename_i p g q h
        obtain ⟨a, x⟩ := p
        obtain ⟨b, y⟩ := q
        simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hn
        have hh := ord3_seq (iv a b (by omega) (gg _ (.head _)).1 (gh _ (.head _)).1)
          (ord3_seq (iv x y (by omega) (gg _ (.head _)).2 (gh _ (.head _)).2)
            (ifn g h (by omega) (fun p h => gg p (.tail _ h)) (fun p h => gh p (.tail _ h))))
        have e : cmpFcns ((a, x) :: g) ((b, y) :: h) = (a.cmp b).then ((x.cmp y).then (cmpFcns g h)) := by
          rw [cmpFcns]; cases a.cmp b <;> cases x.cmp y <;> rfl
        rw [e]; simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using hh

theorem ord3_cmp {a b : Val} (ga : a.ground) (gb : b.ground) : Ord3 (a.cmp b) a.enc b.enc :=
  (ord3_cmp_n _).1 a b (Nat.lt_succ_self _) ga gb

/-- `before a.code b.code`, without building either code. -/
def beforeV (a b : Val) : Bool :=
  if a.ground then (if b.ground then a.cmp b == .lt else true) else !b.ground

theorem beforeV_eq (a b : Val) : beforeV a b = before a.code b.code := by
  have ne : ∀ {x y : List Int}, x < y → x ≠ y := fun h e => List.lt_irrefl _ (e ▸ h)
  unfold beforeV before
  by_cases ga : a.ground <;> by_cases gb : b.ground
  · have h := ord3_cmp ga gb
    have six := code_lt_six ga
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    cases e : a.cmp b <;> rw [e] at h <;> simp only [Ord3] at h
    · have h := h [] []; simp only [List.append_nil] at h
      simp [List.le_of_lt h, ne h]
    · rw [h] at six ⊢; simp [ne six]
    · have h := h [] []; simp only [List.append_nil] at h
      simp [List.not_le.2 h]
  · have six := code_lt_six ga
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.le_of_lt six, ne six]
  · have six := code_lt_six gb
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.not_le.2 six]
  · simp [Val.code, ga, gb]

/-- Each member of `l` in relation `r` to the next. -/
def inChain {α} (r : α → α → Bool) : List α → Bool
  | a :: b :: l => r a b && inChain r (b :: l)
  | _ => true

theorem inChain_pairwise {α} {R : α → α → Prop} {r : α → α → Bool} (hr : ∀ a b, r a b = true → R a b)
    (ht : ∀ a b c, R a b → R b c → R a c) : ∀ {l : List α}, inChain r l = true → l.Pairwise R
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [inChain, Bool.and_eq_true] at h
    have hl := inChain_pairwise hr ht h.2
    refine .cons (fun c hc => ?_) hl
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr _ _ h.1
    · exact ht _ _ _ (hr _ _ h.1) (List.rel_of_pairwise_cons hl hc)

/-- `Canon v`, decided: the order is checked before the members are. -/
def Val.inOrder : Val → Bool
  | .set l => inChain beforeV l && l.attach.all fun ⟨a, _⟩ => a.inOrder
  | .fcn g => inChain (fun p q => beforeV p.1 q.1) g &&
      g.attach.all fun ⟨p, _⟩ => p.1.inOrder && p.2.inOrder
  | _ => true
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

theorem inOrder_canon : ∀ v : Val, v.inOrder = true → Canon v
  | .bool _, _ => .bool _
  | .int _, _ => .int _
  | .str _, _ => .str _
  | .model _, _ => .model _
  | .lazy _, _ => .lazy _
  | .set l, h => by
    rw [Val.inOrder] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine .set (fun a ha => ?_) (inChain_pairwise (α := Val) (R := fun a b => Before a.code b.code) (fun _ _ e => before_iff.1 (beforeV_eq _ _ ▸ e)) (fun _ _ _ h1 h2 => before_trans h1 h2) h.1)
    have := List.sizeOf_lt_of_mem ha
    exact inOrder_canon a (h.2 ⟨a, ha⟩ (List.mem_attach _ _))
  | .fcn g, h => by
    rw [Val.inOrder] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine .fcn (fun p hp => ?_) (fun p hp => ?_)
      (inChain_pairwise (α := Val × Val) (R := fun p q => Before p.1.code q.1.code) (fun _ _ e => before_iff.1 (beforeV_eq _ _ ▸ e)) (fun _ _ _ h1 h2 => before_trans h1 h2) h.1)
    · have := List.sizeOf_lt_of_mem hp
      exact inOrder_canon p.1 (h.2 ⟨p, hp⟩ (List.mem_attach _ _)).1
    · have := List.sizeOf_lt_of_mem hp
      exact inOrder_canon p.2 (h.2 ⟨p, hp⟩ (List.mem_attach _ _)).2
termination_by v => sizeOf v
decreasing_by all_goals (simp_wf; first | omega | (cases p; simp at *; omega))

/-! ## Sorting without codes -/

/-- `decide (a.code ≤ b.code)`, without building either code. -/
def leV (a b : Val) : Bool :=
  if a.ground then (if b.ground then a.cmp b != .gt else true) else !b.ground

theorem leV_eq (a b : Val) : leV a b = decide (a.code ≤ b.code) := by
  unfold leV
  by_cases ga : a.ground <;> by_cases gb : b.ground
  · have h := ord3_cmp ga gb
    simp only [Val.code, ga, gb, ite_true]
    cases e : a.cmp b <;> rw [e] at h <;> simp only [Ord3] at h
    · have h := h [] []; simp only [List.append_nil] at h; simp [List.le_of_lt h]
    · simp [h]
    · have h := h [] []; simp only [List.append_nil] at h; simp [List.not_le.2 h]
  · have six := code_lt_six ga
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.le_of_lt six]
  · have six := code_lt_six gb
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.not_le.2 six]
  · simp [Val.code, ga, gb]

/-- `q.code == p.code && p.code != [6]`, without building either code. -/
def sameV (q p : Val) : Bool := q.ground && p.ground && q.cmp p == .eq

theorem sameV_eq (q p : Val) : sameV q p = (q.code == p.code && p.code != [6]) := by
  have ne : ∀ {x y : List Int}, x < y → x ≠ y := fun h e => List.lt_irrefl _ (e ▸ h)
  unfold sameV
  by_cases gq : q.ground <;> by_cases gp : p.ground
  · have h := ord3_cmp gq gp
    have six := code_lt_six gp
    simp only [Val.code, gq, gp, ite_true] at six ⊢
    cases e : q.cmp p <;> rw [e] at h <;> simp only [Ord3] at h
    · have h := h [] []; simp only [List.append_nil] at h; simp [ne h]
    · simp [h, ne six]
    · have h := h [] []; simp only [List.append_nil] at h; simp [Ne.symm (ne h)]
  · simp [Val.code, gq, gp]
  · have six := code_lt_six gp
    simp only [Val.code, gq, gp, ite_true] at six ⊢
    simp [Ne.symm (ne six)]
  · simp [Val.code, gq, gp]

/-- `sortBy.nub` of the keys `(key ·).code`, comparing keys in place. -/
def nubV {α} (key : α → Val) : List α → List α
  | [] => []
  | p :: l => p :: nubV key (l.dropWhile fun q => sameV (key q) (key p))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

theorem nubV_eq {α} (key : α → Val) : ∀ (l : List α),
    (sortBy.nub (l.map fun a => ((key a).code, a))).map Prod.snd = nubV key l
  | [] => by simp [sortBy.nub, nubV]
  | p :: l => by
    rw [List.map_cons, sortBy.nub, nubV, List.dropWhile_map]
    have e : ((fun q : List Int × α => q.1 == ((key p).code, p).1 && ((key p).code, p).1 != [6]) ∘
        fun a => ((key a).code, a)) = fun q => sameV (key q) (key p) := by
      funext q; simp [sameV_eq]
    rw [e, List.map_cons, nubV_eq key (l.dropWhile _)]
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

/-- `leV` of keys whose `ground` is kept beside each. -/
def leG {α} (key : α → Val) (p q : Bool × α) : Bool :=
  if p.1 then (if q.1 then (key p.2).cmp (key q.2) != .gt else true) else !q.1

/-- `nubV` of keys whose `ground` is kept beside each. -/
def nubG {α} (key : α → Val) : List (Bool × α) → List (Bool × α)
  | [] => []
  | p :: l => p :: nubG key (l.dropWhile fun q => q.1 && p.1 && (key q.2).cmp (key p.2) == .eq)
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

theorem nubG_eq {α} (key : α → Val) : ∀ (l : List α),
    nubG key (l.map fun a => ((key a).ground, a)) = (nubV key l).map fun a => ((key a).ground, a)
  | [] => by simp [nubG, nubV]
  | p :: l => by
    rw [List.map_cons, nubG, nubV, List.dropWhile_map, List.map_cons]
    have e : ((fun q : Bool × α => q.1 && ((key p).ground, p).1 && (key q.2).cmp (key ((key p).ground, p).2) == .eq) ∘
        fun a => ((key a).ground, a)) = fun q => sameV (key q) (key p) := by
      funext q; simp [sameV]
    rw [e, nubG_eq key (l.dropWhile _)]
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

/-- `sortBy (key ·).code`, comparing keys in place, each key's `ground`
found once. -/
def sortV {α} (key : α → Val) (l : List α) : List α :=
  (nubG key ((l.map fun a => ((key a).ground, a)).mergeSort (leG key))).map Prod.snd

theorem sortV_eq {α} (key : α → Val) (l : List α) : sortV key l = sortBy (fun a => (key a).code) l := by
  unfold sortV sortBy
  rw [← List.map_mergeSort (r := fun a b => leV (key a) (key b)) (fun a _ b _ => by simp [leG, leV]),
    ← List.map_mergeSort (r := fun a b => leV (key a) (key b)) (fun a _ b _ => leV_eq _ _), nubG_eq, nubV_eq,
    List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- `Val.canon`, sorting by `leV`. -/
def canonV : Val → Val
  | .set l => .set (sortV id (l.attach.map fun ⟨a, _⟩ => canonV a))
  | .fcn g => .fcn (sortV (·.1) (g.attach.map fun ⟨p, _⟩ => (canonV p.1, canonV p.2)))
  | v => v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

theorem canonV_eq : ∀ v : Val, canonV v = v.canon
  | .set l => by
    rw [canonV, canon_set, sortV_eq]
    congr 2
    apply List.map_congr_left
    rintro ⟨a, ha⟩ -
    have := List.sizeOf_lt_of_mem ha
    exact canonV_eq a
  | .fcn g => by
    rw [canonV, canon_fcn, sortV_eq]
    congr 2
    apply List.map_congr_left
    rintro ⟨p, hp⟩ -
    have := List.sizeOf_lt_of_mem hp
    have h1 : sizeOf p.1 < sizeOf p := by cases p; simp; omega
    have h2 : sizeOf p.2 < sizeOf p := by cases p; simp; omega
    show (canonV p.1, canonV p.2) = (p.1.canon, p.2.canon)
    rw [canonV_eq p.1, canonV_eq p.2]
  | .bool _ | .int _ | .str _ | .model _ | .lazy _ => by unfold canonV Val.canon; rfl
termination_by v => sizeOf v

/-- The compiled `ref` sorts by `leV`, without building codes. -/
@[csimp] theorem canon_fast : @Val.canon = @canonV := by
  funext v; exact (canonV_eq v).symm

/-- `Val.canon`, which leaves a value already in order as it is. -/
def canonFast (v : Val) : Val := if v.inOrder then v else canonV v

theorem canonFast_eq : canonFast = Val.canon := by
  funext v
  unfold canonFast
  split
  · next h => exact (canon_idem v (inOrder_canon v h)).symm
  · exact canonV_eq v

/-! ## Membership of a value of one kind of atoms -/

/-- `a = b` of two Booleans, numbers, strings or model values, of one kind. -/
def atomEq : Val → Val → Option Bool
  | .bool x, .bool y => some (x == y)
  | .int x, .int y => some (x == y)
  | .str x, .str y => some (x == y)
  | .model x, .model y => some (x == y)
  | _, _ => none

/-- Whether `v` equals an element of `l`, read up to the first equal one,
where each element before it is of `v`'s kind of atoms by `atomEq`. -/
def anyAtom (v : Val) : List Val → Option Bool
  | [] => some false
  | u :: l => match atomEq v u with
    | some true => some true
    | some false => anyAtom v l
    | none => none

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

/-- `c.eq` answers `a = b` of two Booleans, numbers, strings or model
values as `==` does. -/
def EqAtoms : Prop := ∀ a b r, atomEq a b = some r → c.eq a b = .ok r

theorem anyAtom_eq {v : Val} {b : Bool} (h : c.EqAtoms) :
    ∀ {l}, anyAtom v l = some b → anyOf (l.map (c.eq v)) = .ok b
  | [], e => by cases e; rfl
  | u :: l, e => by
    unfold anyAtom at e
    split at e
    · next r => cases e; simp only [List.map, h _ _ _ r, anyOf]; rfl
    · next r => simp only [List.map, h _ _ _ r, anyOf]; exact anyAtom_eq h e
    · cases e

/-- `member`, `v` and each element of an enumerated set a value of one
kind of Booleans, numbers, strings or model values compared with `==`;
`atoms` says `c.eq` compares such values so. -/
def memberA (atoms : Bool) (v : Val) : Val → M Bool
  | .set l => match atoms, anyAtom v l with
    | true, some b => .ok b
    | _, _ => c.member v (.set l)
  | S => c.member v S

theorem memberA_eq {atoms : Bool} (h : atoms = true → c.EqAtoms) : c.memberA atoms = c.member := by
  funext v S
  cases S <;> simp only [memberA]
  next l =>
    split
    · next e => rw [member, anyAtom_eq c (h rfl) e]
    · rfl

/-- `strictOps`, as a set: a name is found in it at once. -/
def strictSet : Std.HashSet String := .ofList strictOps

/-- The operators `predicate` makes a Boolean of, as a set. -/
def predicateSet : Std.HashSet String :=
  .ofList ["=", "#", "\\in", "\\notin", "\\subseteq", "~", "<=>", "/\\", "\\/", "=>"]

theorem predicate_set (o : String) (r : M Val) :
    (if predicateSet.contains o then boolean r else r) = predicate o r := by
  simp [predicateSet, predicate, Std.HashSet.contains_ofList]

/-- `op.strictOp`, its operator found in `strictSet`. -/
def strictF (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  if !strictSet.contains o then unknown s!"the operator {o}" else
  if predicateSet.contains o then boolean (go ()) else go ()
where
  go (_ : Unit) : M Val := do
    let vs ← args.mapM fun a => operand o (c.ev σ ρ a)
    c.strict o (← if o == "app" then pure vs else vs.mapM c.force)

theorem strictF_eq (σ : St) (ρ : Env) (o : String) (args : List Expr) :
    c.strictF σ ρ o args = op.strictOp c σ ρ o args := by
  unfold strictF op.strictOp
  rw [predicate_set]
  simp [strictSet, Std.HashSet.contains_ofList, strictF.go]

/-- `op` of an operator no definition names: a connective's second side,
`[A]_v`'s action and `ENABLED`'s states run only where needed. -/
def opB (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  match args with
  | [p, a, b] => if o == "IF" then do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b)
                 else if o == "$in" then c.ev σ ρ p
                 else c.strictF σ ρ o args
  | [e] => match o with
    | "'" => if σ.primed then undef "a primed expression primed again"
             else c.ev (.mk σ.cur σ.nxt true) ρ e
    | "UNCHANGED" => do .bool <$> c.unchanged σ ρ e
    | "ENABLED" => if σ.primed then c.whole σ "ENABLED primed where the next state is not complete yet" fun σ =>
        match σ.nxt with
        | some t => c.ev (.mk t none false) ρ (.op "ENABLED" [e])
        | none => undef "ENABLED primed where there is no next state"
      else match c.w.states with
      | some ts =>
        if e.marked then unknown "ENABLED of an instance over a universe" else
        .bool <$> anyOfL (ts.map fun t _ => c.ev (.mk σ.cur (some t) false) ρ e >>= asBool)
      | none => match c.w.enabled with
        | some f => .bool <$> f σ.cur ρ e
        | none => unknown "ENABLED without a universe of states"
    | "[]" | "<>" => unknown "a temporal formula where a value is needed"
    | _ => c.strictF σ ρ o args
  | [a, v] => match o with
    | "=" | "#" => if a.same v then pure (.bool (o == "=")) else
      predicate o <| bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ v)) fun x y => do
        c.strict o (← [x, y].mapM c.force)
    | "[A]_" => match c.unchanged σ ρ v with
      | .ok true => .ok (.bool true)
      | u => .bool <$> connective "\\/" (c.ev σ ρ a >>= asBool) u
    | "<<A>>_" => .bool <$>
      connectiveL "/\\" (c.ev σ ρ a >>= asBool) fun _ => (! ·) <$> c.unchanged σ ρ v
    | "~>" | "WF_" | "SF_" => unknown "a temporal formula where a value is needed"
    | "/\\" | "\\/" | "=>" => .bool <$>
      connectiveL o (c.ev σ ρ a >>= asBool) fun _ => c.ev σ ρ v >>= asBool
    | _ => c.strictF σ ρ o args
  | _ => c.strictF σ ρ o args

theorem opB_eq {σ : St} {ρ : Env} {o : String} {args : List Expr} (hl : c.lookup ρ o = none) :
    c.opB σ ρ o args = c.op σ ρ o args := by
  rcases args with _ | ⟨p, _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩
  · simp only [opB, op, hl, strictF_eq]
  · unfold opB
    dsimp only
    split
    case h_3 =>
      simp only [op, hl]
      split
      · rfl
      · cases c.w.states with
        | none => rfl
        | some ts => simp only [anyOfL_map]; try rfl
    case h_6 =>
      unfold op
      simp only [hl]
      exact c.strictF_eq σ ρ o _
    all_goals simp only [op, hl]
  · unfold opB
    dsimp only
    split
    case h_3 =>
      simp only [op, hl]
      rcases c.unchanged σ ρ a with e | _ | _ <;> try rfl
      rcases c.ev σ ρ p >>= asBool with e | _ | _ <;> rfl
    case h_11 =>
      unfold op
      simp only [hl]
      exact c.strictF_eq σ ρ o _
    all_goals simp only [op, hl, connectiveL_eq]
  · simp only [opB, op, hl, strictF_eq]
  · simp only [opB, op, hl, strictF_eq]

/-- `lookup`, the world's definitions read from `t`. -/
def lookupT (t : Std.HashMap String Def) (ρ : Env) (x : String) : Option Def := ρ.lookup x <|> t[x]?

/-- `t` gives each name the world's first definition of it. -/
def Table (t : Std.HashMap String Def) : Prop := ∀ x, t[x]? = c.w.defs.lookup x

theorem lookupT_eq {t} (ht : c.Table t) (ρ : Env) (x : String) : lookupT t ρ x = c.lookup ρ x := by
  simp [lookupT, lookup, ht x]

/-- `arg`, through `t`. -/
def argT (t : Std.HashMap String Def) (ρ : Env) : Expr → Def
  | .lambda ps e => .op ps e ρ
  | e@(.name g) => match lookupT t ρ g with
    | some d@(.op (_ :: _) _ _) => d
    | _ => .expr e ρ
  | e => .expr e ρ

theorem argT_eq {t} (ht : c.Table t) (ρ : Env) : argT t ρ = c.arg ρ := by
  funext e
  cases e <;> (simp only [argT, lookupT_eq c ht]; try rfl)

/-- `op`, its operator looked up once, in `t`. -/
def opT (t : Std.HashMap String Def) (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  match lookupT t ρ o with
  | some (.op ps body ρ') =>
    if ps.length != args.length then undef s!"{o} applied to {args.length} arguments"
    else c.ev σ (ps.zip (args.map (argT t ρ)) ++ ρ') body
  | some _ => undef s!"{o} applied to arguments, though it takes none"
  | none => c.opB σ ρ o args

theorem opT_eq {t} (ht : c.Table t) : c.opT t = c.op := by
  funext σ ρ o args
  unfold opT
  rw [lookupT_eq c ht, argT_eq c ht]
  cases hl : c.lookup ρ o with
  | none => exact opB_eq c hl
  | some d => cases d <;> simp [op, hl]

/-- `eval`, through `opT` and `binderF`. -/
def evalT (t : Std.HashMap String Def) (σ : St) (ρ : Env) : Expr → M Val
  | .name x => match lookupT t ρ x with
    | some (.val v) => pure v
    | some (.expr d ρ') => c.ev σ ρ' d
    | some (.op [] d ρ') => c.ev σ ρ' d
    | some (.op ..) => undef s!"the operator {x} without its arguments"
    | none => if c.w.vars.contains x then var σ x else constant x
  | .op o args => c.opT t σ ρ o args
  | .bind b x s body => do c.binderF σ ρ b x (← c.ev σ ρ s >>= c.force) body
  | e => c.eval σ ρ e

theorem evalT_eq {t} (ht : c.Table t) : c.evalT t = c.eval := by
  funext σ ρ e
  cases e <;> first
    | (simp only [evalT, lookupT_eq c ht]; rfl)
    | simp [evalT, eval, opT_eq c ht, binderF_eq]

end Ctx

/-- The world's definitions as a table, each name to its first. -/
def table (defs : Env) : Std.HashMap String Def :=
  defs.foldl (fun t p => t.insertIfNew p.1 p.2) ∅

theorem table_get (defs : Env) (x : String) : (table defs)[x]? = defs.lookup x := by
  suffices ∀ (t : Std.HashMap String Def), (defs.foldl (fun t p => t.insertIfNew p.1 p.2) t)[x]? =
      (t[x]? <|> defs.lookup x) by simpa [table] using this ∅
  induction defs with
  | nil => simp
  | cons p defs ih =>
    intro t
    obtain ⟨y, d⟩ := p
    simp only [List.foldl, ih, Std.HashMap.getElem?_insertIfNew, List.lookup]
    by_cases h : y = x
    · subst h
      cases ht : t[y]? with
      | none =>
        have hm : ¬ y ∈ t := by rw [Std.HashMap.mem_iff_isSome_getElem?, ht]; simp
        simp [hm, ht]
      | some v =>
        have hm : y ∈ t := by rw [Std.HashMap.mem_iff_isSome_getElem?, ht]; rfl
        simp [hm, ht]
    · have h1 : (y == x) = false := beq_false_of_ne h
      have h2 : (x == y) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2]

/-- `tie`, evaluating through `evalT` with the world's definitions in `t`. -/
def tieT (O : Oracle) (w : World) (t : Std.HashMap String Def) : Nat → Ctx
  | 0 =>
    let deep {α} : M α := unknown "an expression nested too deep"
    { O, w, ev := fun _ _ _ => deep, mem := fun _ _ => deep, eq := fun _ _ => deep, app := fun _ _ => deep }
  | n + 1 =>
    let c := tieT O w t n
    { O, w, ev := fun σ ρ e => canonFast <$> c.evalT t σ ρ e, mem := c.memberA (n != 0), eq := c.equal, app := c.apply }

/-- `tie`, its world's definitions read from a table built once. -/
def tieFast (O : Oracle) (w : World) (n : Nat) : Ctx := tieT O w (table w.defs) n

theorem tieT_w (O : Oracle) (w : World) (t) : ∀ n, (tieT O w t n).w = w
  | 0 => rfl
  | _ + 1 => rfl

@[csimp] theorem tie_fast : @tie = @tieFast := by
  funext O w n
  unfold tieFast
  have ht : ∀ n, (tieT O w (table w.defs) n).Table (table w.defs) := fun n x => by
    rw [tieT_w, table_get]
  have ha : ∀ n, (n != 0) = true → (tieT O w (table w.defs) n).EqAtoms := by
    intro n hn a b r e
    cases n with
    | zero => cases hn
    | succ n =>
      show (tieT O w _ n).equal a b = _
      cases a <;> cases b <;> simp_all [atomEq, Ctx.equal, pure, Except.pure]
  induction n with
  | zero => rfl
  | succ n ih => simp only [tie, tieT, ih, Ctx.evalT_eq _ (ht n), canonFast_eq, Ctx.memberA_eq _ (ha n)]

end Ref
