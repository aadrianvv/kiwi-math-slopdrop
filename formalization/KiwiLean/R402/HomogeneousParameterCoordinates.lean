module

public import KiwiLean.R402.PolynomialParameterReduction
public import Mathlib.RingTheory.GradedAlgebra.RingHom

@[expose] public section

/-!
# Homogeneous coordinates in a lifted parameter basis

A degree-one polynomial-parameter map preserves the actual
homogeneous decomposition. Project the expansion in a homogeneous
parameter basis to one total degree. Basis uniqueness then forces
each parameter coefficient to have the corresponding shifted degree.
-/

set_option autoImplicit false

namespace KiwiLean.R402.HomogeneousParameterCoordinates

open Module PolynomialParameterReduction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- Evaluation at genuine degree-one parameters is a graded ring map. -/
def gradedParameterMap (generated : ∀ n, G 1^n = G n) (xs : List A)
    (linear : ∀ x ∈ xs, x ∈ G 1) :
    MvPolynomial.homogeneousSubmodule (Fin xs.length) K →+*ᵍ G where
  __ := (parameterMap xs).toRingHom
  map_mem := by
    intro n p hp
    let H := MvPolynomial.homogeneousSubmodule (Fin xs.length) K
    let phi := parameterMap (K := K) xs
    have one : (H 1).map phi.toLinearMap ≤ G 1 := by
      change (MvPolynomial.homogeneousSubmodule (Fin xs.length) K 1).map phi.toLinearMap ≤ G 1
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i,rfl⟩, rfl⟩
      change (MvPolynomial.aeval xs.get) (MvPolynomial.X i) ∈ G 1
      rw [MvPolynomial.aeval_X]
      exact linear _ (List.get_mem xs i)
    have all : (H n).map phi.toLinearMap ≤ G n := by
      change (MvPolynomial.homogeneousSubmodule (Fin xs.length) K n).map phi.toLinearMap ≤ G n
      rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow, ← generated]
      exact pow_le_pow_left' one n
    exact all ⟨p, hp, rfl⟩

/-- If a basis vector has degree w(i), the coordinate of a degree-n
element at that basis vector is zero below w(i) and otherwise
homogeneous of degree n−w(i). This is forced by the actual basis
coordinates, not a separate compatibility assumption. -/
theorem basis_coordinate_shift [Fintype ι] (generated : ∀ n, G 1^n = G n)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1) :
    letI : Algebra (MvPolynomial (Fin xs.length) K) A := (parameterMap xs).toRingHom.toAlgebra
    ∀ (b : Basis ι (MvPolynomial (Fin xs.length) K) A)
      (w : ι → ℕ) (_homogeneous : ∀ i, b i ∈ G (w i)) {n : ℕ} {a : A}
      (_ha : a ∈ G n) (i : ι),
      (n < w i → b.repr a i = 0) ∧
        (w i ≤ n → (b.repr a i).IsHomogeneous (n - w i)) := by
  classical
  let P := MvPolynomial (Fin xs.length) K
  let _ : Algebra P A := (parameterMap xs).toRingHom.toAlgebra
  intro b w homogeneous n a ha i
  let H := MvPolynomial.homogeneousSubmodule (Fin xs.length) K
  let g := gradedParameterMap G generated xs linear
  let coord (j : ι) : P := if w j ≤ n then (DirectSum.decompose H (b.repr a j) (n-w j) : P) else 0
  have component (j : ι) : GradedAlgebra.proj G n (b.repr a j • b j) = coord j • b j := by
    rw [GradedAlgebra.proj_apply, Algebra.smul_def]
    by_cases h : w j ≤ n
    · rw [DirectSum.coe_decompose_mul_of_right_mem_of_le G (homogeneous j) h,
        show coord j = _ from ite_eq_left h, Algebra.smul_def]
      have compat : algebraMap P A (DirectSum.decompose H (b.repr a j) (n-w j) : P) =
          (DirectSum.decompose G (algebraMap P A (b.repr a j)) (n-w j) : A) :=
        g.map_directSumDecompose
      rw [compat]
    · rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le G (homogeneous j) h,
        show coord j = _ from ite_eq_right h, zero_smul]
  have proj_a : GradedAlgebra.proj G n a = a := by
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same G ha]
  have projected := congrArg (GradedAlgebra.proj G n) (b.sum_repr a)
  rw [map_sum, proj_a] at projected
  simp_rw [component] at projected
  have equals : b.equivFun.symm coord = a := (b.equivFun_symm_apply coord).trans projected
  have point := congrFun (congrArg b.equivFun equals) i
  rw [b.equivFun.apply_symm_apply, b.equivFun_apply] at point
  constructor
  · intro above
    exact point.symm.trans (ite_eq_right (not_le_of_gt above))
  · intro below
    rw [← point, show coord i = _ from ite_eq_left below]
    exact (DirectSum.decompose H (b.repr a i) (n-w i)).property

end

end KiwiLean.R402.HomogeneousParameterCoordinates
