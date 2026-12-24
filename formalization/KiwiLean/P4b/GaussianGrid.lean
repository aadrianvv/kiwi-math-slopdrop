import KiwiLean.P4b.GaussianModel
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Marginals on arbitrary finite time grids, including repeated times. -/
namespace KiwiLean.P4b.Gauss
open MeasureTheory ProbabilityTheory
noncomputable section

variable {ι Ω T : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} {K : T → T → ℝ}

theorem gaussian_grid (hX : IsGaussianProcess X P) (t : ι → T) :
    HasGaussianLaw (fun ω i ↦ X (t i) ω) P := by
  let L : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj ⟨i,Finset.mem_univ _⟩
  exact ((hX.comp_right t).hasGaussianLaw Finset.univ).map_fun L

theorem centered_grid (hX : IsGaussianProcess X P) (hc : ∀ s, ∫ ω, X s ω ∂P = 0)
    (hK : ∀ s u, cov[X s,X u;P] = K s u) (t : ι → T) :
    Centered (P.map (fun ω i ↦ X (t i) ω)) (fun i j ↦ K (t i) (t j)) :=
  centered_map (gaussian_grid hX t) (fun i ↦ hc (t i)) (fun i j ↦ hK (t i) (t j))

#print axioms centered_grid
end
end KiwiLean.P4b.Gauss
