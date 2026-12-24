module

public import KiwiLean.R420.Pairing

public section

/-! # Stress recovery and detection of linear forms

For any homogeneous ideal in characteristic zero, the order-one
derivative span identity is equivalent to injectivity of multiplication
by degree-one elements on the indicated homogeneous piece.
-/
noncomputable section
namespace KiwiLean.R420
open MvPolynomial Module
open scoped Pointwise
set_option autoImplicit false

variable {V K : Type*} [Field K]

@[expose] def partials : List V → MvPolynomial V K → MvPolynomial V K
  | [], p => p
  | i :: l, p => pderiv i (partials l p)

@[expose] def word : List V → MvPolynomial V K
  | [] => 1
  | i :: l => X i * word l

theorem word_hom (l : List V) : (word (K:=K) l).IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one V K
  | cons i l ih =>
    rw [word,List.length_cons,Nat.add_comm]
    exact (isHomogeneous_X K i).mul ih

theorem words_span (m : ℕ) :
    homogeneousSubmodule V K m =
      Submodule.span K {q | ∃ l : List V, l.length = m ∧ word l = q} := by
  rw [← homogeneousSubmodule_one_pow K m,homogeneousSubmodule_one_eq_span_X,Submodule.span_pow]
  congr 1
  induction m with
  | zero =>
    ext q
    simp [word]
  | succ m ih =>
    rw [pow_succ',ih]
    ext q
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨l,h,rfl⟩,rfl⟩
      exact ⟨i :: l,by simp [h],rfl⟩
    rintro ⟨l,h,rfl⟩
    cases l with
    | nil => simp at h
    | cons i l => exact ⟨_,⟨i,rfl⟩,_,⟨l,Nat.succ.inj h,rfl⟩,rfl⟩

theorem partials_hom (l : List V) {p : MvPolynomial V K} {s : ℕ} (h : p.IsHomogeneous s) :
    (partials l p).IsHomogeneous (s-l.length) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [partials,List.length_cons,← Nat.sub_sub]
    exact ih.pderiv

variable [Fintype V]

theorem pair_partials (l : List V) (q p : MvPolynomial V K) :
    pair q (partials l p) = pair (q * word l) p := by
  induction l generalizing q with
  | nil => simp [partials,word]
  | cons i l ih => rw [partials,pair_pderiv,ih,mul_assoc,word]

variable (I : Ideal (MvPolynomial V K))

/-- The homogeneous inverse system of the ideal. -/
@[expose] def stresses (s : ℕ) : Submodule K (MvPolynomial V K) where
  carrier := {p | p.IsHomogeneous s ∧ ∀ q ∈ I, pair q p = 0}
  add_mem' := fun {p r} a b => ⟨(homogeneousSubmodule V K s).add_mem a.1 b.1,
    fun q h => by rw [map_add,a.2 q h,b.2 q h,zero_add]⟩
  zero_mem' := ⟨(homogeneousSubmodule V K s).zero_mem,fun q _ => map_zero _⟩
  smul_mem' := fun c _ a => ⟨(homogeneousSubmodule V K s).smul_mem c a.1,
    fun q h => by rw [map_smul,a.2 q h,smul_zero]⟩

@[expose] def derivatives (m : ℕ) : Submodule K (MvPolynomial V K) :=
  Submodule.span K {r | ∃ p ∈ stresses I (m+1), ∃ l : List V, l.length = m ∧ partials l p = r}

theorem derivatives_le (m : ℕ) : derivatives I m ≤ stresses I 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,l,rfl,rfl⟩
  exact ⟨by simpa using partials_hom l hp.1,fun q hq => by
    rw [pair_partials,hp.2 _ (I.mul_mem_right _ hq)]⟩

omit [Fintype V] in
/-- No nonzero class of degree one annihilates the entire degree-m piece. -/
@[expose] def Detects (m : ℕ) : Prop :=
  ∀ x : MvPolynomial V K, x.IsHomogeneous 1 →
    (∀ y : MvPolynomial V K, y.IsHomogeneous m → x*y ∈ I) → x ∈ I

omit [Fintype V] in
theorem detects_words (m : ℕ) (h : Detects I m)
    {x : MvPolynomial V K} (hx : x.IsHomogeneous 1)
    (w : ∀ l : List V, l.length = m → x * word l ∈ I) : x ∈ I := by
  apply h _ hx
  have b : homogeneousSubmodule V K m ≤
      (I.restrictScalars K).comap (LinearMap.mulLeft K x) := by
    rw [words_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact w _ hl
  exact fun _ h => b h

variable [CharZero K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable (hg : I.IsHomogeneous (homogeneousSubmodule V K))

include hg in
theorem test_stresses {q : MvPolynomial V K} {s : ℕ} (hq : q.IsHomogeneous s)
    (h : ∀ p ∈ stresses I s, pair q p = 0) : q ∈ I := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (I.restrictScalars K) q).mp
  intro f hf
  obtain ⟨p,hp,rep⟩ := pair_repr f s
  have mem : p ∈ stresses I s := by
    refine ⟨hp,fun z hz => ?_⟩
    rw [rep]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ (homogeneousComponent_mem_of_mem hg hz s)
  simpa only [rep,homogeneousComponent_of_mem hq,ite_true] using h p mem

include hg in
theorem derivative_span_iff (m : ℕ) : derivatives I m = stresses I 1 ↔ Detects I m := by
  constructor
  · intro eq x hx ann
    apply test_stresses I hg hx
    have le : derivatives I m ≤ (pair x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,l,rfl,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [pair_partials]
      exact hp.2 _ (ann _ (word_hom l))
    rw [eq] at le
    exact fun _ hp => LinearMap.mem_ker.mp (le hp)
  intro det
  refine le_antisymm (derivatives_le I m) fun z hz => ?_
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  obtain ⟨x,hx,rep⟩ := pair_repr f 1
  have mem : x ∈ I := by
    apply detects_words I m det hx
    intro l hl
    subst m
    apply test_stresses I hg (hx.mul (word_hom l))
    rw [Nat.add_comm 1]
    intro p hp
    rw [← pair_partials,pair_symm,rep,
      homogeneousComponent_of_mem (show (partials l p).IsHomogeneous 1 by
        simpa using partials_hom l hp.1),ite_eq_left rfl]
    exact (Submodule.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨p,hp,l,rfl,rfl⟩)
  have he := hz.2 x mem
  rw [pair_symm,rep,homogeneousComponent_of_mem hz.1,ite_eq_left rfl] at he
  exact he

#print axioms derivative_span_iff
end KiwiLean.R420
