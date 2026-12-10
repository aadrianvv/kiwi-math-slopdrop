import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-! Wave 3.1. The relation `missing i j` records the arcs of the directed
complement. The projective line over K is represented by `Option K`. -/
namespace KiwiLean.Wave3_1

variable {V K : Type*} [Fintype V] [Field K]

def Feasible (K : Type*) [Field K] (missing : V → V → Prop) (k : ℕ) : Prop :=
  ∃ A : Matrix V V K, A.rank ≤ k ∧ (∀ i, A i i ≠ 0) ∧ ∀ i j, missing i j → A i j = 0

def Fair {V C : Type*} (missing : V → V → Prop) (c : V → C) : Prop :=
  (∀ i j, missing i j → c i ≠ c j) ∧
    ∀ i j k, missing i j → missing i k → c j = c k

private theorem factor (A : Matrix V V K) {k : ℕ} (hk : A.rank = k) :
    ∃ (u : V → Fin k → K) (v : Fin k → V → K),
      ∀ i j, A i j = ∑ t, u i t * v t j := by
  classical
  let S := Submodule.span K (Set.range A.col)
  have hd : Module.finrank K S = k := A.rank_eq_finrank_span_cols.symm.trans hk
  let b := (Module.finBasis K S).reindex (finCongr hd)
  let col (j : V) : S := ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨fun i t => (b t).val i, fun t j => b.repr (col j) t, ?_⟩
  intro i j
  have e := congrArg (fun x : S => x.val i) (b.sum_repr (col j))
  simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm, col, Matrix.col_apply] using e.symm

private theorem twoFactors (A : Matrix V V K) (h : A.rank ≤ 2) :
    ∃ a b x y : V → K, ∀ i j, A i j = a i * x j + b i * y j := by
  rcases (show A.rank = 0 ∨ A.rank = 1 ∨ A.rank = 2 by omega) with e | e | e
  · obtain ⟨u,v,h⟩ := factor A e
    exact ⟨0,0,0,0, fun i j => by simpa using h i j⟩
  · obtain ⟨u,v,h⟩ := factor A e
    exact ⟨fun i => u i 0,0,v 0,0,fun i j => by simpa using h i j⟩
  · obtain ⟨u,v,h⟩ := factor A e
    exact ⟨fun i => u i 0,fun i => u i 1,v 0,v 1,fun i j => by simpa [Fin.sum_univ_two] using h i j⟩

private noncomputable def line (x y : K) : Option K := open Classical in
  if x = 0 then none else some (y / x)

private theorem dot_zero {a b x y : K} (row : a ≠ 0 ∨ b ≠ 0) (col : x ≠ 0 ∨ y ≠ 0) :
    a*x + b*y = 0 ↔ line x y = line b (-a) := by
  classical
  by_cases hx : x = 0 <;> by_cases hb : b = 0
  · simp [line,hx,hb]
  · have hy := col.resolve_left (not_not.mpr hx)
    simp [line,hx,hb,hy]
  · have ha := row.resolve_right (not_not.mpr hb)
    simp [line,hx,hb,ha]
  · simp only [line,hx,hb,ite_false,Option.some.injEq,div_eq_div_iff hx hb]
    constructor <;> intro h <;> linear_combination h

private def fst : Option K → K | none => 0 | some _ => 1
private def snd : Option K → K | none => 1 | some t => t

private theorem det_zero (s t : Option K) :
    snd s * fst t + (-fst s) * snd t = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [fst,snd, ← sub_eq_add_neg,sub_eq_zero]

/-- Scalar fitting rank at most two is exactly fair coloring by the projective line. -/
theorem rank_two_iff_fair (missing : V → V → Prop) :
    Feasible K missing 2 ↔ ∃ c : V → Option K, Fair missing c := by
  classical
  constructor
  · rintro ⟨A,hr,diag,off⟩
    obtain ⟨a,b,x,y,form⟩ := twoFactors A hr
    have nonzero (i : V) := diag i
    simp_rw [form] at nonzero
    have rows (i : V) : a i ≠ 0 ∨ b i ≠ 0 := by
      by_contra! e; exact nonzero i (by simp [e.1,e.2])
    have cols (i : V) : x i ≠ 0 ∨ y i ≠ 0 := by
      by_contra! e; exact nonzero i (by simp [e.1,e.2])
    have ker (i j : V) := dot_zero (rows i) (cols j)
    have edge (i j : V) (h : missing i j) := (ker i j).mp ((form i j).symm.trans (off i j h))
    exact ⟨fun i => line (x i) (y i), fun i j h he =>
      nonzero i ((ker i i).mpr (he.trans (edge i j h))),
      fun i j k hj hk => (edge i j hj).trans (edge i k hk).symm⟩
  · rintro ⟨c,proper,common⟩
    have chooseLine (i : V) : ∃ t : Option K, t ≠ c i ∧ ∀ j, missing i j → t = c j := by
      by_cases h : ∃ j, missing i j
      · obtain ⟨j,hj⟩ := h
        exact ⟨c j, (proper i j hj).symm, fun k hk => common i j k hj hk⟩
      · obtain ⟨t,ht⟩ := exists_ne (c i)
        exact ⟨t,ht,fun j hj => (h ⟨j,hj⟩).elim⟩
    choose t ht he using chooseLine
    let U : Matrix V (Fin 2) K := fun i => ![snd (t i), -fst (t i)]
    let W : Matrix (Fin 2) V K := fun j i => ![fst (c i), snd (c i)] j
    have vanishes (i j : V) : (U * W) i j = 0 ↔ t i = c j := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simpa only [U,W,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using det_zero (t i) (c j)
    exact ⟨U * W, (Matrix.rank_mul_le_left ..).trans (by simpa using U.rank_le_card_width),
      fun i h => ht i ((vanishes i i).mp h), fun i j h => (vanishes i j).mpr (he i j h)⟩

/-- Rank at most one is equivalent to having no missing arcs. -/
theorem rank_one_iff (missing : V → V → Prop) :
    Feasible K missing 1 ↔ ∀ i j, ¬missing i j := by
  classical
  constructor
  · rintro ⟨A,h,diag,off⟩ i j hmiss
    rcases (show A.rank = 0 ∨ A.rank = 1 by omega) with hr | hr
    · obtain ⟨u,v,e⟩ := factor A hr
      exact diag i (by simpa using e i i)
    · obtain ⟨u,v,e⟩ := factor A hr
      simp only [Fin.sum_univ_one] at e
      have hi : u i 0 ≠ 0 := fun z => diag i (by simp [e,z])
      have hj : v 0 j ≠ 0 := fun z => diag j (by simp [e,z])
      exact mul_ne_zero hi hj ((e i j).symm.trans (off i j hmiss))
  · intro h
    let U : Matrix V (Fin 1) K := fun _ _ => 1
    let W : Matrix (Fin 1) V K := fun _ _ => 1
    exact ⟨U * W,(Matrix.rank_mul_le_left ..).trans (by simpa using U.rank_le_card_width),
      fun i => by rw [Matrix.mul_apply,Fin.sum_univ_one]; simp [U,W],fun i j hij => (h i j hij).elim⟩

/-- One original vertex per label and two auxiliary vertices per input edge. For
edge e=(a,b), the complete list of missing arcs is r(e)→b, s(e)→a, s(e)→r(e). -/
def gadget {V E : Type*} (a b : E → V) : V ⊕ (E ⊕ E) → V ⊕ (E ⊕ E) → Prop
  | .inr (.inl e), .inl v => v = b e
  | .inr (.inr e), .inl v => v = a e
  | .inr (.inr e), .inr (.inl d) => d = e
  | _, _ => False

omit [Fintype V] in
private theorem gadget_iff {E C : Type*} [Nontrivial C] (a b : E → V) :
    (∃ c : _ → C, Fair (gadget a b) c) ↔ ∃ c : V → C, ∀ e, c (a e) ≠ c (b e) := by
  classical
  constructor
  · rintro ⟨c,proper,common⟩
    refine ⟨fun v => c (.inl v), fun e he => ?_⟩
    have h₁ := common (.inr (.inr e)) (.inr (.inl e)) (.inl (a e)) rfl rfl
    exact proper (.inr (.inl e)) (.inl (b e)) rfl (h₁.trans he)
  · rintro ⟨c,h⟩
    choose d hd using fun e => exists_ne (c (a e))
    let col : V ⊕ (E ⊕ E) → C := Sum.elim c (Sum.elim (fun e => c (a e)) d)
    have target : ∀ e y, gadget a b (.inr (.inr e)) y → col y = c (a e) := by
      intro e y hy
      rcases y with v | (f | f)
      · exact congrArg c hy
      · exact congrArg (fun g => c (a g)) hy
      · exact hy.elim
    have only : ∀ e y, gadget a b (.inr (.inl e)) y → y = .inl (b e) := by
      rintro e (v | (f | f)) hy
      · exact congrArg Sum.inl hy
      · exact hy.elim
      · exact hy.elim
    refine ⟨col, ?_, ?_⟩
    · rintro (v | (e | e)) j hj
      · exact hj.elim
      · rw [only e j hj]; exact h e
      · rw [target e j hj]; exact hd e
    · rintro (v | (e | e)) j k hj hk
      · exact hj.elim
      · rw [only e j hj,only e k hk]
      · exact (target e j hj).trans (target e k hk).symm

/-- The exact-two fixed-field recognition problem on this explicit gadget is
equivalent to ordinary (|K|+1)-colorability. A nonempty edge set rules out rank
one. The NP-completeness theorem for graph coloring and the Turing-machine
complexity of constructing the gadget are external to this module. -/
theorem coloring_iff_exact_two [Fintype K] {E : Type*} [Fintype E] [Nonempty E]
    (a b : E → V) :
    (∃ c : V → Fin (Fintype.card K + 1), ∀ e, c (a e) ≠ c (b e)) ↔
      Feasible K (gadget a b) 2 ∧ ¬Feasible K (gadget a b) 1 := by
  classical
  let pal := Fintype.equivFinOfCardEq (α := Option K) (Fintype.card_option)
  have small : ¬ Feasible K (gadget a b) 1 := by
    intro h
    let e : E := Classical.arbitrary E
    exact (rank_one_iff _).mp h (.inr (.inl e)) (.inl (b e)) rfl
  rw [and_iff_left small, rank_two_iff_fair, gadget_iff]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨pal.symm ∘ c, fun e => pal.symm.injective.ne (h e)⟩
  · rintro ⟨c,h⟩
    exact ⟨pal ∘ c, fun e => pal.injective.ne (h e)⟩

#print axioms rank_two_iff_fair
#print axioms rank_one_iff
#print axioms coloring_iff_exact_two

end KiwiLean.Wave3_1
