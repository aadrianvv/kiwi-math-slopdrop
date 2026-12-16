module

public import KiwiLean.R402.MixedJetDifferential
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# R402 §4: homogeneous directional derivatives are onto

Straighten a nonzero direction by a linear shear, then integrate one
monomial at a time. This supplies an arbitrary binary polynomial of
degree l from the r-th directional derivative in degree l+r.
-/

set_option autoImplicit false

open MvPolynomial
open scoped BigOperators

namespace KiwiLean.R402.MixedJetDifferential

noncomputable section

variable {K : Type*} [Field K]

/-- A polynomial antiderivative in the coordinate i; leave the other coordinate unchanged. -/
private def primitiveAt (i : Fin 2) (P : Binary K) : Binary K :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single i 1) (P.coeff d / ((d i : K) + 1))

private theorem primitiveAt_homogeneous (i : Fin 2) {P : Binary K} {l : ℕ}
    (degree : P.IsHomogeneous l) : (primitiveAt i P).IsHomogeneous (l + 1) := by
  apply IsHomogeneous.sum
  intro d hd
  apply isHomogeneous_monomial
  have d_degree : d.degree = l := by
    rw [Finsupp.degree_eq_weight_one]
    exact degree (Finsupp.mem_support_iff.mp hd)
  rw [map_add, Finsupp.degree_single, d_degree]

private theorem pderiv_primitiveAt [CharZero K] (i : Fin 2) (P : Binary K) :
    pderiv i (primitiveAt i P) = P := by
  rw [primitiveAt, map_sum]
  conv_rhs => rw [P.as_sum]
  apply Finset.sum_congr rfl
  intro d _
  have denominator : ((d i : K) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (d i))
  simp only [pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ denominator]

/-- First coordinate has directional derivative 1; all other coordinates have derivative 0. -/
private def straightCoordinate (v : Fin 2 → K) (i j : Fin 2) : Binary K :=
  if j = i then C (v i)⁻¹ * X i else X j - C (v j / v i) * X i

private def inverseCoordinate (v : Fin 2 → K) (i j : Fin 2) : Binary K :=
  if j = i then C (v i) * X i else X j + C (v j) * X i

private def straighten (v : Fin 2 → K) (i : Fin 2) : Binary K →ₐ[K] Binary K :=
  aeval (straightCoordinate v i)

private def unstraighten (v : Fin 2 → K) (i : Fin 2) : Binary K →ₐ[K] Binary K :=
  aeval (inverseCoordinate v i)

private theorem straightCoordinate_homogeneous (v : Fin 2 → K) (i j : Fin 2) :
    (straightCoordinate v i j).IsHomogeneous 1 := by
  by_cases same : j = i
  · rw [straightCoordinate, ite_eq_left same]
    exact isHomogeneous_C_mul_X (v i)⁻¹ i
  · rw [straightCoordinate, ite_eq_right same]
    exact (isHomogeneous_X K j).sub (isHomogeneous_C_mul_X (v j / v i) i)

private theorem inverseCoordinate_homogeneous (v : Fin 2 → K) (i j : Fin 2) :
    (inverseCoordinate v i j).IsHomogeneous 1 := by
  by_cases same : j = i
  · rw [inverseCoordinate, ite_eq_left same]
    exact isHomogeneous_C_mul_X (v i) i
  · rw [inverseCoordinate, ite_eq_right same]
    exact (isHomogeneous_X K j).add (isHomogeneous_C_mul_X (v j) i)

private theorem straighten_unstraighten (v : Fin 2 → K) (i : Fin 2) (nonzero : v i ≠ 0) :
    (straighten v i).comp (unstraighten v i) = AlgHom.id K (Binary K) := by
  apply MvPolynomial.algHom_ext
  intro j
  change straighten v i (aeval (inverseCoordinate v i) (X j)) = X j
  simp only [aeval_X]
  by_cases same : j = i
  · subst j
    simp only [inverseCoordinate, ite_true, map_mul, straighten, aeval_C,
      MvPolynomial.algebraMap_eq, aeval_X, straightCoordinate]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ nonzero, map_one, one_mul]
  · simp [inverseCoordinate, straighten, straightCoordinate, same, div_eq_mul_inv,
      MvPolynomial.algebraMap_eq]
    ring

private theorem directional_X (v : Fin 2 → K) (j : Fin 2) :
    directionalDifferential v (X j) = C (v j) := by
  fin_cases j <;> simp [directional_apply]

private theorem directional_C_mul (v : Fin 2 → K) (c : K) (P : Binary K) :
    directionalDifferential v (C c * P) = C c * directionalDifferential v P := by
  simp only [directional_apply, pderiv_C_mul]
  ring

private theorem directional_mul (v : Fin 2 → K) (P Q : Binary K) :
    directionalDifferential v (P * Q) = directionalDifferential v P * Q +
      P * directionalDifferential v Q := by
  simp only [directional_apply, pderiv_mul]
  ring

private theorem directional_straightCoordinate (v : Fin 2 → K)
    (i : Fin 2) (nonzero : v i ≠ 0) (j : Fin 2) :
    directionalDifferential v (straightCoordinate v i j) = if i = j then 1 else 0 := by
  by_cases same : i = j
  · subst j
    simp only [straightCoordinate, ite_true, directional_C_mul, directional_X,
      ← map_mul, inv_mul_cancel₀ nonzero, map_one]
  · simp only [straightCoordinate, ite_eq_right same, ite_eq_right (Ne.symm same), map_sub,
      directional_C_mul, directional_X, ← map_mul, div_mul_cancel₀ _ nonzero, sub_self]

private theorem directional_straighten (v : Fin 2 → K) (i : Fin 2) (nonzero : v i ≠ 0)
    (P : Binary K) : directionalDifferential v (straighten v i P) =
      straighten v i (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [straighten, directional_apply]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    simp only [map_mul, directional_mul, hP, pderiv_mul, map_add]
    have x : straighten v i (X j) = straightCoordinate v i j := by simp [straighten]
    rw [x, directional_straightCoordinate v i nonzero]
    by_cases same : i = j
    · subst j
      simp
    · simp [pderiv_X, same, Ne.symm same]

private theorem directional_pow_straighten (v : Fin 2 → K) (i : Fin 2) (nonzero : v i ≠ 0)
    (r : ℕ) (P : Binary K) : (directionalDifferential v ^ r) (straighten v i P) =
      straighten v i (((pderiv i).toLinearMap ^ r) P) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
    exact directional_straighten v i nonzero _

private theorem exists_pderiv_pow [CharZero K] (i : Fin 2) (r : ℕ)
    {l : ℕ} {P : Binary K} (degree : P.IsHomogeneous l) :
    ∃ Q : Binary K, Q.IsHomogeneous (l + r) ∧ ((pderiv i).toLinearMap ^ r) Q = P := by
  induction r with
  | zero => exact ⟨P, by simpa only [Nat.add_zero], rfl⟩
  | succ r ih =>
    obtain ⟨Q, Q_degree, hQ⟩ := ih
    refine ⟨primitiveAt i Q, primitiveAt_homogeneous i Q_degree, ?_⟩
    rw [pow_succ, Module.End.mul_apply]
    change ((pderiv i).toLinearMap ^ r) (pderiv i (primitiveAt i Q)) = P
    rw [pderiv_primitiveAt, hQ]

/-- For a nonzero direction v, the r-th derivative maps binary grade l+r onto binary grade l. -/
theorem exists_directional_pow_homogeneous [CharZero K] {v : Fin 2 → K} (nonzero : v ≠ 0)
    (r : ℕ) {l : ℕ} {P : Binary K} (degree : P.IsHomogeneous l) :
    ∃ Q : Binary K, Q.IsHomogeneous (l + r) ∧ (directionalDifferential v ^ r) Q = P := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! allZero
    exact nonzero (funext allZero)
  have original_degree : (unstraighten v i P).IsHomogeneous l := by
    simpa only [unstraighten, one_mul] using degree.aeval _ (inverseCoordinate_homogeneous v i)
  obtain ⟨Q, Q_degree, hQ⟩ := exists_pderiv_pow i r original_degree
  refine ⟨straighten v i Q, ?_, ?_⟩
  · simpa only [straighten, one_mul] using Q_degree.aeval _ (straightCoordinate_homogeneous v i)
  · rw [directional_pow_straighten v i hi, hQ]
    exact DFunLike.congr_fun (straighten_unstraighten v i hi) P

/-- A single surviving mixed root can contribute any desired pullback in grade l. The
factorial in the exact determinant identity is invertible in characteristic zero. -/
theorem exists_determinant_pow_mixed [CharZero K] (u : Fin 2 → K)
    (lJet : Fin 2 × Fin 2 → K) (nonzero : transverseDirection u lJet ≠ 0)
    (r : ℕ) {l : ℕ} {P : Binary K} (degree : P.IsHomogeneous l) :
    ∃ Q : Binary K, Q.IsHomogeneous (l + r) ∧
      (determinantDifferential ^ r) (pullback u Q * matrixLinear lJet ^ r) = pullback u P := by
  obtain ⟨Q, Q_degree, hQ⟩ := exists_directional_pow_homogeneous nonzero r
    (degree.C_mul ((r.factorial : K)⁻¹))
  refine ⟨Q, Q_degree, ?_⟩
  have factorial_nonzero : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero r)
  rw [determinant_power_exact, hQ, map_mul]
  have hc : pullback u (C (r.factorial : K)⁻¹) = C (r.factorial : K)⁻¹ := by simp [pullback]
  rw [hc, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ factorial_nonzero,
    map_one, one_mul]

end

end KiwiLean.R402.MixedJetDifferential
