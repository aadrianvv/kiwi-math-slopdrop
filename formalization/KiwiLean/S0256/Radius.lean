module

public import KiwiLean.S0256.Eigenvalue
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace KiwiLean.S0256

open scoped BigOperators Topology Matrix.Norms.L2Operator

noncomputable section

def signedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q : ι → Fin 2) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => signValue (q i)) * A

def signRealRadiusSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Set ℝ :=
  {a | a = 0 ∨ ∃ (q : ι → Fin 2) (r : ℝ),
    IsRealEigenvalue (signedMatrix A q) r ∧ |r| = a}

def signRealRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  sSup (signRealRadiusSet A)

theorem signValue_eq_one_or_neg_one (k : Fin 2) :
    signValue k = 1 ∨ signValue k = -1 := by
  fin_cases k <;> simp

theorem finite_isRealEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : {r | IsRealEigenvalue A r}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic A).ne_zero).subset
  intro r hr
  exact (isRealEigenvalue_iff_isRoot_charpoly A r).mp hr

theorem finite_signRealRadiusSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (signRealRadiusSet A).Finite := by
  have hset : signRealRadiusSet A = insert 0
      (⋃ q : ι → Fin 2, abs '' {r | IsRealEigenvalue (signedMatrix A q) r}) := by
    ext a
    simp [signRealRadiusSet]
  rw [hset]
  exact (Set.finite_iUnion fun q => (finite_isRealEigenvalue (signedMatrix A q)).image abs).insert 0

theorem signRealRadiusSet_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (signRealRadiusSet A).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem signRealRadius_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : signRealRadius A ∈ signRealRadiusSet A := by
  exact (signRealRadiusSet_nonempty A).csSup_mem (finite_signRealRadiusSet A)

theorem abs_isRealEigenvalue_le_norm_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q : ι → Fin 2) {r : ℝ}
    (hr : IsRealEigenvalue (signedMatrix A q) r) :
    |r| ≤ ‖signedMatrix A q‖ := by
  obtain ⟨x, hx, hAx⟩ := hr
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let y : EuclideanSpace ℝ ι := (‖xE‖⁻¹) • xE
  have hxE : xE ≠ 0 := by
    simpa [xE, WithLp.toLp_eq_zero] using hx
  have hnorm : ‖xE‖ ≠ 0 := norm_ne_zero_iff.mpr hxE
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hnorm]
  have hEx : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (signedMatrix A q) xE = r • xE := by
    dsimp [xE]
    rw [hAx]
    rfl
  have hEy : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (signedMatrix A q) y = r • y := by
    simp [y, hEx, smul_smul, mul_comm]
  have hle := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (signedMatrix A q)).le_opNorm y
  rw [hEy, Matrix.l2_opNorm_toEuclideanCLM, hy, mul_one, norm_smul, hy, mul_one,
    Real.norm_eq_abs] at hle
  exact hle

theorem exists_unit_euclidean_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q : ι → Fin 2) {r : ℝ}
    (hr : IsRealEigenvalue (signedMatrix A q) r) :
    ∃ y : EuclideanSpace ℝ ι, ‖y‖ = 1 ∧
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (signedMatrix A q) y = r • y := by
  obtain ⟨x, hx, hAx⟩ := hr
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let y : EuclideanSpace ℝ ι := (‖xE‖⁻¹) • xE
  have hxE : xE ≠ 0 := by
    simpa [xE, WithLp.toLp_eq_zero] using hx
  have hnorm : ‖xE‖ ≠ 0 := norm_ne_zero_iff.mpr hxE
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hnorm]
  have hEx : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (signedMatrix A q) xE = r • xE := by
    dsimp [xE]
    rw [hAx]
    rfl
  refine ⟨y, hy, ?_⟩
  simp [y, hEx, smul_smul, mul_comm]

theorem norm_signedMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (q : ι → Fin 2) : ‖signedMatrix A q‖ ≤ ‖A‖ := by
  have hdiag : ‖Matrix.diagonal (fun i => signValue (q i))‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rcases signValue_eq_one_or_neg_one (q i) with hi | hi <;> rw [hi] <;> norm_num
    · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      have h := norm_le_pi_norm (fun i => signValue (q i)) i
      have hi : ‖signValue (q i)‖ = 1 := by
        rcases signValue_eq_one_or_neg_one (q i) with hi | hi <;> rw [hi] <;> norm_num
      rw [hi] at h
      exact h
  calc
    ‖signedMatrix A q‖ ≤ ‖Matrix.diagonal (fun i => signValue (q i))‖ * ‖A‖ :=
      Matrix.l2_opNorm_mul _ _
    _ = ‖A‖ := by rw [hdiag, one_mul]

theorem bddAbove_signRealRadiusSet {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) : BddAbove (signRealRadiusSet A) := by
  refine ⟨‖A‖, ?_⟩
  intro a ha
  rcases ha with rfl | ⟨q, r, hr, rfl⟩
  · exact norm_nonneg A
  · exact (abs_isRealEigenvalue_le_norm_signed A q hr).trans (norm_signedMatrix_le A q)

theorem signRealRadius_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) : 0 ≤ signRealRadius A := by
  exact le_csSup (bddAbove_signRealRadiusSet A) (Or.inl rfl)

theorem signRealRadius_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) : signRealRadius A ≤ ‖A‖ := by
  apply csSup_le (signRealRadiusSet_nonempty A)
  intro a ha
  rcases ha with rfl | ⟨q, r, hr, rfl⟩
  · exact norm_nonneg A
  · exact (abs_isRealEigenvalue_le_norm_signed A q hr).trans (norm_signedMatrix_le A q)

theorem abs_isRealEigenvalue_le_signRealRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (q : ι → Fin 2) {r : ℝ}
    (hr : IsRealEigenvalue (signedMatrix A q) r) :
    |r| ≤ signRealRadius A := by
  exact le_csSup (bddAbove_signRealRadiusSet A) (Or.inr ⟨q, r, hr, rfl⟩)

theorem exists_signed_eigenvalue_abs_eq_signRealRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : 0 < signRealRadius A) :
    ∃ (q : ι → Fin 2) (r : ℝ),
      IsRealEigenvalue (signedMatrix A q) r ∧ |r| = signRealRadius A := by
  rcases signRealRadius_mem A with h0 | hmem
  · rw [h0] at h
    exact (lt_irrefl 0 h).elim
  · exact hmem

def flipSign {ι : Type*} (q : ι → Fin 2) : ι → Fin 2 :=
  fun i => if q i = 0 then 1 else 0

theorem signValue_flipSign {ι : Type*} (q : ι → Fin 2) (i : ι) :
    signValue (flipSign q i) = -signValue (q i) := by
  have hq : q i = 0 ∨ q i = 1 := by omega
  rcases hq with hq | hq <;> simp [flipSign, signValue, hq]

theorem signedMatrix_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (q : ι → Fin 2) :
    signedMatrix (A - B) q = signedMatrix A q - signedMatrix B q := by
  simp only [signedMatrix, Matrix.mul_sub]

theorem signedMatrix_flipSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q : ι → Fin 2) :
    signedMatrix A (flipSign q) = -signedMatrix A q := by
  ext i j
  simp [signedMatrix, signValue_flipSign, neg_mul]

theorem isRealEigenvalue_signedMatrix_flipSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {q : ι → Fin 2} {r : ℝ}
    (hr : IsRealEigenvalue (signedMatrix A q) r) :
    IsRealEigenvalue (signedMatrix A (flipSign q)) (-r) := by
  obtain ⟨x, hx, hAx⟩ := hr
  refine ⟨x, hx, ?_⟩
  rw [signedMatrix_flipSign, Matrix.neg_mulVec, hAx]
  simp

theorem exists_signed_eigenvalue_eq_signRealRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : 0 < signRealRadius A) :
    ∃ q : ι → Fin 2, IsRealEigenvalue (signedMatrix A q) (signRealRadius A) := by
  obtain ⟨q, r, hr, habs⟩ := exists_signed_eigenvalue_abs_eq_signRealRadius A h
  rcases eq_or_eq_neg_of_abs_eq habs with hrq | hrq
  · rw [hrq] at hr
    exact ⟨q, hr⟩
  · rw [hrq] at hr
    refine ⟨flipSign q, ?_⟩
    simpa using isRealEigenvalue_signedMatrix_flipSign hr

theorem det_sub_diagonal_mul_lower_bound_signRealRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (S : ι → ℝ) (hS : ∀ i, S i = 1 ∨ S i = -1)
    {r : ℝ} (hr : signRealRadius A < r) :
    (r - signRealRadius A) ^ Fintype.card ι ≤
      (r • (1 : Matrix ι ι ℝ) - Matrix.diagonal S * A).det := by
  apply det_sub_diagonal_mul_lower_bound_of_eigenvalues A S hS
    (signRealRadius_nonneg A) hr
  intro q mu hmu
  exact abs_isRealEigenvalue_le_signRealRadius A q hmu

end

end KiwiLean.S0256
