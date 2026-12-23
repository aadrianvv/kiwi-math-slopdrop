import KiwiLean.R404.Dec23FinitePhysicalTail
import KiwiLean.R404.TriangularCompactProfiles
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! R404: critical normalization. The prior VOLUME input is a
cumulative finite-cluster tail. A telescoping power sequence
derives the exact density constant from the literal q-limit. -/

noncomputable section

open Set Filter Function Finset MeasureTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

def criticalAtomParameter : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num⟩

/-- The prior VOLUME normalization is the asymptotic tail at p_c,
including only finite clusters. -/
def CriticalCumulativeLimit (cV : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)^sizeExponent*finiteClusterVolumeTail criticalAtomParameter n) atTop (𝓝 cV)

theorem critical_profile_normalization {L cV : ℝ}
    (exactSizes : Tendsto (fun n : ℕ => scaledCardinalityDiff 0 n criticalAtomParameter) atTop (𝓝 L))
    (priorVolume : CriticalCumulativeLimit cV) :
    L = sizeExponent*cV := by
  have hζ : 0 < sizeExponent := by norm_num [sizeExponent_eq]
  have H := finiteClusterVolumeTail_tendsto_of_scaled_mass criticalAtomParameter hζ
    (show Tendsto (fun n : ℕ => (n:ℝ)^(1+sizeExponent)*fullVolumeMass criticalAtomParameter n) atTop (𝓝 L) by
      simpa only [scaledCardinalityDiff,diff,Nat.cast_zero,add_zero] using exactSizes)
  have he := tendsto_nhds_unique H priorVolume
  simpa only [mul_comm] using (div_eq_iff hζ.ne').mp he

theorem critical_profile_normalization_of_window {F : ℕ → ℝ → ℝ} {cV : ℝ}
    (window : ∀ ε > 0, ∀ᶠ n in atTop,
      |scaledCardinalityDiff 0 n criticalAtomParameter-F 0 0| < ε)
    (priorVolume : CriticalCumulativeLimit cV) : F 0 0 = sizeExponent*cV :=
  critical_profile_normalization (Metric.tendsto_nhds.mpr (fun ε hε => by
    simpa only [Real.dist_eq] using window ε hε)) priorVolume

#print axioms finiteClusterVolumeTail_tendsto_of_scaled_mass
#print axioms critical_profile_normalization_of_window

end KiwiLean.R404.Triangular

