import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Spec.Arith
import Manyanlib.Ref.Spec.Laws
import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.Module

/-! # `tla` and sequences

What a sequence of `Seq(S)` is: `seqOf` of a list of `S`, so that what `Len`,
`Head`, `Tail`, `Append` and `\o` give of it is what they give of the list.
And the prelude's operators, as a generated file's definitions have them. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

theorem mem_Seq_seqOf (h : M.Axioms) {s S : U} :
    M.holds (M.mem s (M.Seq S)) ↔ ∃ l, s = M.seqOf l ∧ ∀ u ∈ l, M.holds (M.mem u S) := by
  constructor
  · intro hs
    obtain ⟨n, hf⟩ := (holds_mem_Seq h).1 hs
    obtain ⟨hf, hd, hv⟩ := (holds_mem_FuncSet h).1 hf
    have dom : ∀ i < n, M.holds (M.mem (M.ofInt (i + 1)) (M.DOMAIN s)) := fun i hi => by
      rw [hd]; exact (holds_mem_intvl h (i := 1) (j := n)).2 ⟨_, rfl, by omega, by omega⟩
    let l := (List.range n).map fun i => M.fapply s (M.ofInt ((i : _root_.Nat) + 1))
    have len : l.length = n := by simp [l]
    refine ⟨l, ?_, fun u hu => ?_⟩
    · unfold seqOf
      refine (holds_eq.1 hf).trans ((law_fcn_ext h).2 ⟨by rw [len]; exact hd, fun k hk => ?_⟩)
      have hk' := hk
      rw [hd] at hk'
      obtain ⟨z, rfl, h1, h2⟩ := (holds_mem_intvl h (i := 1) (j := n)).1 hk'
      obtain ⟨i, rfl⟩ : ∃ i : _root_.Nat, z = i + 1 := ⟨(z - 1).toNat, by omega⟩
      have hi : i < l.length := by omega
      have dk : M.holds (M.mem (M.ofInt (i + 1)) (M.intvl M.one (M.ofInt l.length))) := by
        rw [len, ← hd]; exact hk
      refine Eq.trans ?_ (Fcn_apply h dk)
      refine Eq.trans ?_ (seqOf_apply h hi).symm
      simp [l]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
      exact hv _ (hd ▸ dom i (List.mem_range.1 hi))
  · rintro ⟨l, rfl, hl⟩
    exact seqOf_mem_Seq h hl

theorem empty_mem_Seq (h : M.Axioms) (S : U) : M.holds (M.mem (M.tuple []) (M.Seq S)) := by
  rw [tuple_eq h]; exact seqOf_mem_Seq h (by simp)

theorem Len_mem_Nat (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) :
    M.holds (M.mem (M.Len s) M.Nat) := by
  obtain ⟨l, rfl, -⟩ := (mem_Seq_seqOf h).1 hs
  rw [Len_seqOf h]; exact (ofInt_mem_Nat h).2 (by omega)

theorem Seq_mem_FuncSet (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) :
    M.holds (M.mem s (M.FuncSet (M.intvl (M.ofInt 1) (M.Len s)) S)) := by
  obtain ⟨l, rfl, hl⟩ := (mem_Seq_seqOf h).1 hs
  rw [Len_seqOf h, holds_mem_FuncSet h]
  refine ⟨by unfold seqOf; exact h.fcnIsAFcn _ _, by unfold seqOf; exact DOMAIN_Fcn h _ _, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
  rw [seqOf_apply h hi]; exact hl _ (List.getElem_mem hi)

theorem Seq_apply_mem (h : M.Axioms) {s S k : U} (hs : M.holds (M.mem s (M.Seq S)))
    (hk : M.holds (M.mem k (M.intvl (M.ofInt 1) (M.Len s)))) : M.holds (M.mem (M.fapply s k) S) :=
  ((holds_mem_FuncSet h).1 (Seq_mem_FuncSet h hs)).2.2 _ hk

theorem Len_eq_zero (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) :
    M.Len s = M.ofInt 0 ↔ s = M.tuple [] := by
  obtain ⟨l, rfl, -⟩ := (mem_Seq_seqOf h).1 hs
  rw [Len_seqOf h, tuple_eq h]
  constructor
  · intro e
    have : l = [] := List.eq_nil_of_length_eq_zero (by have := ofInt_inj h e; omega)
    rw [this]
  · intro e
    rw [seqOf_inj h e]; rfl

/-- A sequence of `S` not empty, as its first element and the rest. -/
theorem Seq_cons (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) (hn : s ≠ M.tuple []) :
    ∃ x l, s = M.seqOf (x :: l) ∧ M.holds (M.mem x S) ∧ ∀ u ∈ l, M.holds (M.mem u S) := by
  obtain ⟨l, rfl, hl⟩ := (mem_Seq_seqOf h).1 hs
  cases l with
  | nil => exact absurd (tuple_eq h []).symm hn
  | cons x l => exact ⟨x, l, rfl, hl x (.head _), fun u hu => hl u (.tail _ hu)⟩

theorem Head_mem (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) (hn : s ≠ M.tuple []) :
    M.holds (M.mem (M.fapply s (M.ofInt 1)) S) := by
  obtain ⟨x, l, rfl, hx, -⟩ := Seq_cons h hs hn
  have : M.fapply (M.seqOf (x :: l)) (M.ofInt 1) = x := seqOf_apply h (i := 0) (by simp)
  rwa [this]

theorem tail_cons (h : M.Axioms) (x : U) (l : List U) : M.tail (M.seqOf (x :: l)) = M.seqOf l :=
  tail_seqOf h (x := x) (Len_seqOf h _) fun _ hi => seqOf_apply h hi

theorem Tail_mem (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) (hn : s ≠ M.tuple []) :
    M.holds (M.mem (M.tail s) (M.Seq S)) := by
  obtain ⟨x, l, rfl, -, hl⟩ := Seq_cons h hs hn
  rw [tail_cons h]; exact seqOf_mem_Seq h hl

theorem Len_Tail (h : M.Axioms) {s S : U} (hs : M.holds (M.mem s (M.Seq S))) (hn : s ≠ M.tuple []) :
    M.Len (M.tail s) = M.subint (M.Len s) (M.ofInt 1) := by
  obtain ⟨x, l, rfl, -, -⟩ := Seq_cons h hs hn
  rw [tail_cons h, Len_seqOf h, Len_seqOf h, subint_ofInt h]
  congr 1; simp

theorem concat_mem (h : M.Axioms) {s t S : U} (hs : M.holds (M.mem s (M.Seq S))) (ht : M.holds (M.mem t (M.Seq S))) :
    M.holds (M.mem (M.concat s t) (M.Seq S)) := by
  obtain ⟨a, rfl, ha⟩ := (mem_Seq_seqOf h).1 hs
  obtain ⟨b, rfl, hb⟩ := (mem_Seq_seqOf h).1 ht
  rw [concat_seqOf' h]
  exact seqOf_mem_Seq h fun u hu => (List.mem_append.1 hu).elim (ha u) (hb u)

theorem Len_concat (h : M.Axioms) {s t S T : U} (hs : M.holds (M.mem s (M.Seq S)))
    (ht : M.holds (M.mem t (M.Seq T))) : M.Len (M.concat s t) = M.addint (M.Len s) (M.Len t) := by
  obtain ⟨a, rfl, -⟩ := (mem_Seq_seqOf h).1 hs
  obtain ⟨b, rfl, -⟩ := (mem_Seq_seqOf h).1 ht
  rw [concat_seqOf' h, Len_seqOf h, Len_seqOf h, Len_seqOf h, addint_ofInt h]
  congr 1; simp

theorem Append_mem (h : M.Axioms) {s x S : U} (hs : M.holds (M.mem s (M.Seq S))) (hx : M.holds (M.mem x S)) :
    M.holds (M.mem (M.concat s (M.tuple [x])) (M.Seq S)) := by
  refine concat_mem h hs ?_
  rw [tuple_eq h]; exact seqOf_mem_Seq h (by simpa using hx)

theorem Len_Append (h : M.Axioms) {s S : U} (x : U) (hs : M.holds (M.mem s (M.Seq S))) :
    M.Len (M.concat s (M.tuple [x])) = M.addint (M.Len s) (M.ofInt 1) := by
  obtain ⟨a, rfl, -⟩ := (mem_Seq_seqOf h).1 hs
  rw [tuple_eq h, concat_seqOf' h, Len_seqOf h, Len_seqOf h, addint_ofInt h]
  congr 1; simp

/-! ## The prelude's operators in a module's definitions -/

/-- The prelude's operator `o`. -/
noncomputable def preFun (M : Model U) (o : _root_.String) : List (Arg U) → Exp U :=
  match M.preludeScope.lookup o with
  | some (.op f) => f
  | _ => fun _ _ => M.default

/-- A name neither the module's definitions nor its constants have is the
prelude's. -/
theorem lookup_prelude_op {κ : Scope U} {D : List (_root_.String × List _root_.String × Expr)} {o : _root_.String}
    {k : _root_.Nat} (ho : (o, k) ∈ preOps) (hD : o ∉ D.map (·.1)) (hκ : o ∉ κ.map (·.1)) :
    (M.scopeOf (κ ++ M.preludeScope) D).lookup o = some (.op (M.preFun o)) := by
  obtain ⟨ps, ρ₀, d, hl, -⟩ := preludeScope_pre (M := M) ho
  have : κ.lookup o = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    exact bne_iff_ne.2 fun e => hκ (List.mem_map.2 ⟨p, hp, e.symm⟩)
  rw [scopeOf_lookup hD, List.lookup_append, this, Option.none_or, preFun, hl]

theorem preFun_apply {o : _root_.String} (As : List (Exp U)) (ho : (o, As.length) ∈ preOps) (m : Moment U) :
    M.preFun o (As.map .exp) m = M.preludeOp o (As.map (· m)) := by
  obtain ⟨ps, ρ₀, d, hl, hd⟩ := preludeScope_pre (M := M) ho
  rw [preFun, hl]; exact hd As m rfl

theorem preFun_head (s : Exp U) (m : Moment U) : M.preFun "Head" [.exp s] m = M.fapply (s m) (M.ofInt 1) :=
  preFun_apply [s] (by simp [preOps]) m
theorem preFun_tail (s : Exp U) (m : Moment U) : M.preFun "Tail" [.exp s] m = M.tail (s m) :=
  preFun_apply [s] (by simp [preOps]) m
theorem preFun_concat (s t : Exp U) (m : Moment U) : M.preFun "\\o" [.exp s, .exp t] m = M.concat (s m) (t m) :=
  preFun_apply [s, t] (by simp [preOps]) m
theorem preFun_append (s e : Exp U) (m : Moment U) :
    M.preFun "Append" [.exp s, .exp e] m = M.concat (s m) (M.tuple [e m]) :=
  preFun_apply [s, e] (by simp [preOps]) m
theorem preFun_subseq (s a b : Exp U) (m : Moment U) :
    M.preFun "SubSeq" [.exp s, .exp a, .exp b] m = M.subseq (s m) (a m) (b m) :=
  preFun_apply [s, a, b] (by simp [preOps]) m

end Manyanlib.Ref.Spec.Model
