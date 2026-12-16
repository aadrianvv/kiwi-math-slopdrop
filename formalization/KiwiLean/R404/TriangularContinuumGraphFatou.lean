import KiwiLean.R404.TriangularContinuumGraphApprox
import KiwiLean.R404.TriangularSpatialNull

/-! Fatou gives an integrable continuum graph profile from the
uniform discrete graph sum, using exact half-open cell areas. -/

noncomputable section

open Set Filter MeasureTheory Finset Function
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

open VolumeGraph

theorem integrableOn_continuumGraphWeight {m : ℕ} (B : ℕ)
    (E : Finset (Fin (m+1) × Fin (m+1))) (hLoop : Loopless E) (hOut : OutDegreeOne E) :
    IntegrableOn (continuumGraphWeight E) (coordinateTupleBox B m) := by
  let μ : Measure (Fin m → ℝ×ℝ) := volume.restrict (coordinateTupleBox B m)
  let F (n : ℕ) (y : Fin m → ℝ×ℝ) := ENNReal.ofReal (continuumGraphApprox B E n y)
  let G (y : Fin m → ℝ×ℝ) := ENNReal.ofReal (continuumGraphWeight E y)
  let A : ℝ := (72*((B:ℝ)+1)^2)^m
  have hLim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (G y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_coordinateTupleBox B m),
      ae_restrict_of_ae (ae_anchoredCoordinates_injective m)] with y hBox hInj
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_continuumGraphApprox E hLoop hBox hInj)
  have hBound (n : ℕ) : (∫⁻ y, F n y ∂μ) ≤ ENNReal.ofReal A := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    change (∫⁻ y, ENNReal.ofReal (continuumGraphApprox B E n y)) ≤ ENNReal.ofReal A
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_continuumGraphApprox B E n)
      (Eventually.of_forall (continuumGraphApprox_nonneg B E n))]
    exact ENNReal.ofReal_le_ofReal (integral_continuumGraphApprox_le B E hLoop hOut n)
  have hMax : liminf (fun n => ∫⁻ y, F n y ∂μ) atTop ≤ ENNReal.ofReal A :=
    liminf_le_of_frequently_le' (Eventually.of_forall hBound).frequently
  have hF (n : ℕ) : Measurable (F n) := (measurable_continuumGraphApprox B E n).ennreal_ofReal
  have hTotal : (∫⁻ y, G y ∂μ) ≤ ENNReal.ofReal A := calc
    _ = ∫⁻ y, liminf (fun n => F n y) atTop ∂μ :=
      lintegral_congr_ae (hLim.mono fun y hy => hy.liminf_eq.symm)
    _ ≤ _ := (lintegral_liminf_le (μ := μ) hF).trans hMax
  change Integrable (continuumGraphWeight E) μ
  refine ⟨(measurable_continuumGraphWeight E).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (continuumGraphWeight_nonneg E))).mpr
  exact hTotal.trans_lt ENNReal.ofReal_lt_top

def continuumNeighborMajorant {m : ℕ} (B : ℕ) (C : ℝ) (y : Fin m → ℝ×ℝ) : ℝ :=
  (coordinateTupleBox B m).indicator
    (fun z => C^(m+1)* ∑ f : NeighborMap (Fin (m+1)), continuumGraphWeight (neighborEdges f) z) y

theorem integrable_continuumNeighborMajorant {m : ℕ} (B : ℕ) (C : ℝ) :
    Integrable (continuumNeighborMajorant (m := m) B C) := by
  unfold continuumNeighborMajorant
  apply (integrable_indicator_iff (measurableSet_coordinateTupleBox B m)).mpr
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro f _
  exact integrableOn_continuumGraphWeight B (neighborEdges f)
    (neighborEdges_loopless f) (neighborEdges_outDegreeOne f)

#print axioms integrableOn_continuumGraphWeight
#print axioms integrable_continuumNeighborMajorant

end KiwiLean.R404.Triangular

