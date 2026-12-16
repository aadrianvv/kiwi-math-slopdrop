import KiwiLean.R191.WetGain
import KiwiLean.R191.VolumeLower
import KiwiLean.R191.WetPoissonLower

/-! # The wet-part lower bound for hull-volume variance

An independent route to the volume portions of Bárány–Reitzner (2010),
Theorems 1.3 and 2.1: use separated expected gains and the first-order
projection, then transfer by conditioning on the Poisson count.
Both the constant and the cutoff are uniform in the unit-volume body.
-/
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace KiwiLean.R191

/-- Fixed sample size, with the wet threshold taken at that very size. -/
theorem binomial_volume_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ K : Set (Ambient d),
      IsCompact K → Convex ℝ K → volume K = 1 →
      c * (1/(n:ℝ)) * wetVolume K (1/n) ≤
        variance (sample (hullVolume volume) n) (iid (volume.restrict K) n) := by
  obtain ⟨a,ha,hg⟩ := eventual_volume_gains (volume : Measure (Ambient d)) d
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  have hb := coreFraction_pos d
  refine ⟨coreFraction d * (a/4)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  obtain _|n := n
  · omega
  intro K hK hc hvol
  obtain ⟨hw,hdeep⟩ := hN n (by omega) K (finrank_euclideanSpace_fin) hK hc hvol
  rw [Nat.cast_succ]
  exact binomial_volume_lower_of_gains hK hc hvol (by omega : 0 < n) ha hb hw hdeep

/-- Poisson sample size, uniformly for large real intensities. -/
theorem poisson_volume_lower {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ K : Set (Ambient d),
      IsCompact K → Convex ℝ K → volume K = 1 →
      c * (1/(r:ℝ)) * wetVolume K (1/r) ≤
        variance id (poissonLaw (volume.restrict K) (hullVolume volume) r) := by
  obtain ⟨c,hc,h⟩ := binomial_volume_lower d
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨lowerPoissonFactor d c,lowerPoissonFactor_pos d hc,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ≥0),eventually_ge_atTop (2*(N:ℝ≥0))] with r hr hNr
  intro K hK hcv hvol
  exact poisson_volume_lower_of_binomial hd hK hcv hvol (by exact_mod_cast hr)
    (N := N) (by exact_mod_cast hNr) hc (fun n hn => hN n hn K hK hcv hvol)

end KiwiLean.R191

