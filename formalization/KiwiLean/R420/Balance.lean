module

public import KiwiLean.R420.Powers
public import KiwiLean.R420.Reconstruction

/-! # A cancellation rule for a bilinear defect

If the sum over all choices of the distinguished factor vanishes, and
that factor exchanges with any outside multiplier, then the defect itself
vanishes. Insert r+1 copies of the same linear form and induct on the
number of remaining factors. -/
public section
noncomputable section
namespace KiwiLean.R420.Balance
open MvPolynomial P26a.FaceRing
set_option autoImplicit false

variable {V A K : Type*} [Field K] [Fintype V] [CommRing A] [Algebra K A]
    (π : MvPolynomial V K →ₐ[K] A) (B : A →ₗ[K] A →ₗ[K] A)
    {k j r : ℕ}

theorem split (x : V → K) (p : MvPolynomial V K) (r : ℕ) :
    (∑ i, B (π (X i)) (π (pderiv i (form x ^ (r+1) * p)))) =
    (r+1) • B (π (form x)) (π (form x)^r * π p) +
    ∑ i, B (π (X i)) (π (form x)^(r+1) * π (pderiv i p)) := by
  have term (i : V) :
      pderiv i (form x^(r+1)) * p = (r+1) • x i • (form x^r * p) := by
    rw [pderiv_pow,pderiv_form,Nat.add_sub_cancel,mul_assoc,mul_assoc,
        mul_left_comm _ (C _),C_mul',nsmul_eq_mul]
  simp only [pderiv_mul,term,map_add,map_nsmul,map_smul,map_mul,map_pow,
    Finset.sum_add_distrib,← Finset.smul_sum]
  congr 2
  conv_rhs => lhs; rw [form]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]

variable (sum : ∀ p : MvPolynomial V K, p.IsHomogeneous (k+1) →
    ∑ i, B (π (X i)) (π (pderiv i p)) = 0)
    (swap : ∀ v w : V → K, ∀ c : MvPolynomial V K, c.IsHomogeneous k →
      B (π (form v)) (π c) * π (form w) = B (π (form w)) (π c) * π (form v))

include sum swap in
theorem repeated [CharZero K] (x : V → K) (p : MvPolynomial V K)
    (hp : p.IsHomogeneous j) (eq : r+j = k) :
    B (π (form x)) (π (form x)^r * π p) * π (form x)^j = 0 := by
  have hom (n : ℕ) : (form x^n).IsHomogeneous n := by
    induction n with
    | zero => rw [pow_zero]; exact isHomogeneous_one _ _
    | succ n ih => rw [pow_succ]; exact ih.mul (form_hom _)
  induction j generalizing r p with
  | _ =>
    have e := sum (form x^(r+1) * p) (by
      convert (hom (r+1)).mul hp using 1; omega)
    rw [split] at e
    apply (smul_right_injective A (show ((r+1:ℕ) : K) ≠ 0 from
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
    dsimp only
    rw [smul_zero,Nat.cast_smul_eq_nsmul,← smul_mul_assoc,add_eq_zero_iff_eq_neg.mp e,
        neg_mul,Finset.sum_mul,neg_eq_zero]
    apply Finset.sum_eq_zero
    intro i _
    first
    | have h0 := (mem_homogeneousSubmodule _ _).mpr hp
      rw [homogeneousSubmodule_zero,Submodule.one_eq_span,Submodule.mem_span_singleton] at h0
      obtain ⟨c,rfl⟩ := h0
      simp [Derivation.map_smul]
    | rename_i j ih _
      have hq : (form x^(r+1) * pderiv i p).IsHomogeneous k := by
        convert (hom (r+1)).mul (hp.pderiv (i:=i)) using 1; omega
      obtain ⟨y,hy⟩ := form_exists (isHomogeneous_X K i)
      have a := swap y x _ hq
      rw [hy,map_mul,map_pow] at a
      rw [pow_succ' (π (form x)) j,← mul_assoc,a,mul_right_comm]
      rw [ih (r:=r+1) _ (hp.pderiv (i:=i)) (by omega),zero_mul]

include sum swap in
theorem vanish [CharZero K] {d : ℕ} {U : Submodule K A} {tr : A →ₗ[K] K}
    (soc : Socle U d tr) (hd : k+2+(k+1) ≤ d)
    (span : ∀ u ∈ U, ∃ a : V → K, π (form a) = u)
    (x : V → K) (p : MvPolynomial V K) (hp : p.IsHomogeneous k)
    (deg : B (π (form x)) (π p) ∈ U^(k+2)) :
    B (π (form x)) (π p) = 0 := by
  apply soc.strip_powers hd deg
  intro u hu
  obtain ⟨y,rfl⟩ := span _ hu
  have a := repeated π B sum swap y p hp (Nat.zero_add k)
  rw [pow_zero,one_mul] at a
  rw [pow_succ' (π (form y)) k,← mul_assoc,swap _ _ _ hp,mul_right_comm,a,zero_mul]

#print axioms vanish
end KiwiLean.R420.Balance
