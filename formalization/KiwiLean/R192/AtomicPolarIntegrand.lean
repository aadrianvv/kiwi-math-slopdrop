import KiwiLean.R192.AtomicHessianMatrix
import KiwiLean.R192.StableAtomicTilt

/-! # Actual equation (8) on every regular atomic chamber -/

namespace KiwiLean.R192.AtomicPolarIntegrand

open Matrix MeasureTheory
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicHessianMatrix
  KiwiLean.R192.AtomicDeterminantIntegration KiwiLean.R192.StableAtomicTilt
  KiwiLean.R192.PositiveStableLaw
open scoped InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem atomic_polar_integrand (a : ι → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (regular : ∀ i, ⟪a i, x⟫_ℝ ≠ 0)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    let p := 2 * α
    let V : Matrix (Fin n) ι ℝ := fun i j => (WithLp.ofLp (a j)) i
    let t (i : ι) := ⟪a i, x⟫_ℝ ^ 2
    Real.exp (-(potential p a x)) * (hessianMatrix p a x).det =
      (p * (p - 1) / α) ^ n *
        (∫ s : ι → ℝ, (∏ i, Real.exp (-(t i * s i))) * (weightedAtoms V s).det
          ∂Measure.pi (fun _ : ι => stableLaw α)) := by
  intro p V t
  have ht : ∀ i, 0 < t i := fun i => sq_pos_of_ne_zero (regular i)
  have expEq : (∑ i, t i ^ α) = potential p a x := by
    unfold potential
    apply Finset.sum_congr rfl
    intro i _
    change (⟪a i, x⟫_ℝ ^ 2) ^ α = |⟪a i, x⟫_ℝ| ^ (2 * α)
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have powEq (i : ι) : t i ^ (α - 1) = |⟪a i, x⟫_ℝ| ^ (p - 2) := by
    change (⟪a i, x⟫_ℝ ^ 2) ^ (α - 1) = |⟪a i, x⟫_ℝ| ^ (2 * α - 2)
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  have hs : hessianMatrix p a x =
      (p * (p - 1) / α) • weightedAtoms V (fun i => α * t i ^ (α - 1)) := by
    apply Matrix.ext
    intro i j
    simp only [hessianMatrix, coefficient, Matrix.sum_apply, Matrix.smul_apply,
      weightedAtoms, smul_eq_mul, vecMulVec_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [powEq]
    change (p * (p - 1) * |⟪a k, x⟫_ℝ| ^ (p - 2)) * ((WithLp.ofLp (a k)) i * (WithLp.ofLp (a k)) j) =
      p * (p - 1) / α * ((α * |⟪a k, x⟫_ℝ| ^ (p - 2)) * ((WithLp.ofLp (a k)) i * (WithLp.ofLp (a k)) j))
    field_simp
  rw [integral_stable_atomic_tilt V hα hα₁ t ht, expEq, hs, Matrix.det_smul, Fintype.card_fin]
  ring

end
end KiwiLean.R192.AtomicPolarIntegrand
