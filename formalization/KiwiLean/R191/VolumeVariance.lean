import KiwiLean.R191.VolumeShell
import KiwiLean.R191.BinomialVariance

/-!
# R191 §5: binomial upper bound for the actual hull volume

The fixed-body bound for the variance of the unclipped volume now requires
only the classical wet-part comparison (2), stated at the reference scale.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace KiwiLean.R191

variable {d n : ℕ} {K : Set (Ambient d)}

theorem clippedShellChange (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : d+1 ≤ n) :
    ShellChange K (clippedHullVolume volume K) n 1 1 := by
  have he : Module.finrank ℝ (Ambient d) = d := finrank_euclideanSpace_fin
  have h := ae_clippedHullVolume_shell (n := n) volume hK.measurableSet hc hvol
    (by rw [he]; exact hd) (by rwa [he])
  unfold ShellChange
  simpa only [he,pow_one] using h

/-- Clipping by K is a version change on a null set only. -/
theorem hullVolume_eq_clipped_ae (hK : IsCompact K) (hc : Convex ℝ K) (hvol : volume K = 1)
    (n : ℕ) :
    sample (hullVolume volume) n =ᵐ[iid (volume.restrict K) n]
      sample (clippedHullVolume volume K) n := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  filter_upwards [ae_iid_range_subset hK.measurableSet n] with y hy
  exact (clippedHullVolume_eq volume hc hy).symm

theorem clippedHullVolume_bound (hvol : volume K = 1) (n : ℕ) (u : Fin n → Ambient d) :
    |sample (clippedHullVolume volume K) n u| ≤ (2:ℝ)^n := by
  rw [sample,clippedHullVolume,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono Set.inter_subset_right (by simp [hvol])).trans
    ((show volume.real K = 1 by simp [Measure.real_def,hvol]).le.trans
      (one_le_pow₀ (by norm_num)))

/-- The unclipped random hull volume at n+1 observations. The factor
depends on d and the constant L in (2), not on K or the sample size. -/
theorem binomial_volume_upper (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (hwet : WetComparison K ((n:ℝ)+1) L) :
    variance (sample (hullVolume volume) (n+1)) (iid (volume.restrict K) (n+1)) ≤
      binomialFactor d 1 L 1 * (1/((n:ℝ)+1)) * wetVolume K (1/((n:ℝ)+1)) := by
  have hreg := regular_clippedHullVolume volume hK.measurableSet (by simp [hvol])
  rw [variance_congr (hullVolume_eq_clipped_ae hK hc hvol (n+1))]
  refine (binomial_variance_of_shellChange hd hK hc hvol hn hL zero_le_one hwet (hreg _)
    (hreg _) (clippedShellChange hd hK hc hvol (by omega))).trans_eq ?_
  rw [pow_one]
  field_simp

end KiwiLean.R191
