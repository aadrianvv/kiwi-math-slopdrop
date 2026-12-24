import KiwiLean.R192.GaussianLaplaceMixture
import KiwiLean.R192.StableMatrixPositive
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Integrate the actual stable-matrix equation by Gaussian Tonelli -/

namespace KiwiLean.R192.StableGaussianMixture

open MeasureTheory Matrix GaussianQuadraticIntegral GaussianLaplaceMixture
  FiniteMarkedPoisson PositiveStableLaw SigmaFinitePoissonLaplace MarkedStableLaplace
  StableMatrixLaplace StableMatrixPositive
open scoped ENNReal BigOperators
noncomputable section

theorem measurable_matrixSum {D ι : Type*} [MeasurableSpace D] [Nonempty D] [Fintype ι]
    (direction : D → ι → ℝ) (hm : ∀ i, Measurable (fun u => direction u i)) :
    Measurable (matrixSum direction) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun η => ∑' k, matrixPiece direction k η i j)
  apply Measurable.tsum
  intro k
  let g (z : ℝ × D) := (direction z.2 i * direction z.2 j) * mark z.1
  have hg : Measurable g := ((hm i).comp measurable_snd).mul
    ((hm j).comp measurable_snd) |>.mul (measurable_mark.comp measurable_fst)
  have heq : (fun η : Cloud (ℝ × D) => matrixPiece direction k η i j) =
      fun η => markedSum g (η k) := by
    funext η
    simp [matrixPiece, rankOne, markedSum, g, Matrix.sum_apply]
  rw [heq]
  exact (measurable_markedSum hg).comp (measurable_pi_apply k)

theorem sphere_gaussian_mixture {n : ℕ} [Nonempty (Fin n)]
    (ν : Measure (UnitDirections (Fin n))) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    (∫⁻ x : Euclidean n, ENNReal.ofReal
      (Real.exp (-(∫ u, |WithLp.ofLp x ⬝ᵥ u.val| ^ (2 * α) ∂ν)))) =
    ∫⁻ η, ENNReal.ofReal
      (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (matrixSum Subtype.val η).det) ∂markedCloud ν α := by
  obtain ⟨positive, laplace⟩ := unit_sphere_stable_matrix ν hα hα₁ span
  have dm (i : Fin n) : Measurable (fun u : UnitDirections (Fin n) => u.val i) :=
    ((continuous_apply i).comp continuous_subtype_val).measurable
  apply gaussian_tonelli_of_laplace (markedCloud ν α) (matrixSum Subtype.val)
    (measurable_matrixSum Subtype.val dm) positive
  intro x
  simp_rw [quadratic_eq_dot]
  exact laplace (WithLp.ofLp x)

end
end KiwiLean.R192.StableGaussianMixture
