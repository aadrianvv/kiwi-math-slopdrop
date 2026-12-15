import KiwiLean.R192.FiniteBorelQuantization
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! # Uniform pushforward error for continuous kernels on a compact direction space -/
namespace KiwiLean.R192.UniformDirectionIntegrals
open MeasureTheory Set
noncomputable section

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The estimate is uniform in the second variable of the kernel. -/
theorem uniform_pushforward [CompactSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] (k : X × X → ℝ) (hk : Continuous k)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ f : X → X, Measurable f ∧ (Set.range f).Finite ∧ (∀ x, dist x (f x) < ρ) ∧
      ∀ x, |(∫ u, k (u, x) ∂μ.map f) - (∫ u, k (u, x) ∂μ)| < ε := by
  let c : ℝ := ε / (μ.real univ + 1)
  have hc : 0 < c := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hk) c hc
  obtain ⟨f, hfm, hff, hfd⟩ := FiniteBorelQuantization.exists_finite_borel_approximation (X := X) (lt_min hδ hρ)
  refine ⟨f, hfm, hff, (fun x => (hfd x).trans_le (min_le_right _ _)), fun x => ?_⟩
  have hcont : Continuous (fun u => k (u, x)) := hk.comp (continuous_id.prodMk continuous_const)
  have hmeas := hcont.measurable
  let _ : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have hi1 : Integrable (fun u => k (u, x)) (μ.map f) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u => k (u, x)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_map hfm.aemeasurable hmeas.aestronglyMeasurable]
  have hif : Integrable (fun u => k (f u, x)) μ := hi1.comp_aemeasurable hfm.aemeasurable
  rw [← integral_sub hif hi2, ← Real.norm_eq_abs]
  have hbound : ∀ u, ‖k (f u, x) - k (u, x)‖ ≤ c := by
    intro u
    have hd : dist (f u, x) (u, x) < δ := by
      rw [Prod.dist_eq]
      simp only [dist_self, max_lt_iff]
      exact ⟨by rw [dist_comm]; exact (hfd u).trans_le (min_le_left _ _), hδ⟩
    exact (by simpa only [Real.dist_eq, Real.norm_eq_abs] using (hmod hd).le)
  refine (norm_integral_le_of_norm_le_const (ae_of_all μ hbound)).trans_lt ?_
  dsimp [c]
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < μ.real univ + 1)]
  nlinarith

end
end KiwiLean.R192.UniformDirectionIntegrals
