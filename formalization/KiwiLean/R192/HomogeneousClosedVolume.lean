import KiwiLean.R192.HomogeneousVolumeIntegral

/-! # Closed and open homogeneous sublevels have the same volume -/
namespace KiwiLean.R192.HomogeneousClosedVolume
open MeasureTheory Set Module Filter
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem volume_closed_eq_strict {p : ℝ} (hp : 0 < p) (F : E → ℝ)
    (hom : ∀ (c : ℝ) (x : E), 0 < c → F (c • x) = c ^ p * F x) :
    volume {x | F x ≤ 1} = volume {x | F x < 1} := by
  let opened := volume {x | F x < 1}
  let closed := volume {x | F x ≤ 1}
  let q : ℝ := (finrank ℝ E : ℝ) / p
  have hle : opened ≤ closed := measure_mono (fun x hx => show F x ≤ 1 from le_of_lt hx)
  by_cases openFin : opened = ∞
  · exact hle.antisymm' (by rw [openFin]; exact le_top)
  have upper (t : ℝ) (ht : 1 < t) : closed ≤ ENNReal.ofReal (t ^ q) * opened :=
    (measure_mono (fun x hx => lt_of_le_of_lt hx ht)).trans_eq
      (HomogeneousVolumeIntegral.volume_strict_sublevel hp (zero_lt_one.trans ht) F hom)
  have closedFin : closed ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top openFin) (upper 2 (by norm_num))
  have upperReal (t : ℝ) (ht : 1 < t) : closed.toReal ≤ t ^ q * opened.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top openFin) (upper t ht)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_lt_one.trans ht).le _)] using h
  have limit : Tendsto (fun t : ℝ => t ^ q * opened.toReal) (𝓝[>] (1 : ℝ)) (𝓝 opened.toReal) := by
    have cont : Continuous (fun t : ℝ => t ^ q * opened.toReal) :=
      (Real.continuous_rpow_const (by dsimp [q]; positivity)).mul continuous_const
    have atOne : ContinuousWithinAt (fun t : ℝ => t ^ q * opened.toReal) (Ioi 1) 1 :=
      cont.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, Real.one_rpow, one_mul] using atOne
  change closed = opened
  refine le_antisymm ?_ hle
  have around : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t :=
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))
  have bound : closed.toReal ≤ opened.toReal :=
    ge_of_tendsto limit (Filter.Eventually.mono around upperReal)
  rw [← ENNReal.ofReal_toReal closedFin, ← ENNReal.ofReal_toReal openFin]
  exact ENNReal.ofReal_le_ofReal bound
end
end KiwiLean.R192.HomogeneousClosedVolume
