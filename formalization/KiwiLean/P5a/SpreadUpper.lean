import KiwiLean.P5a.SpreadPower
import KiwiLean.P5a.SpreadLower

/-! # Sharp upper power for all spread-out laws

The original walk need not itself have a density, nor does the full law
of any fixed convolution power. A nonzero absolutely continuous component
of one convolution power is enough. -/

namespace KiwiLean.P5a.Renewal
open MeasureTheory Filter Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem spread_out_upper (h : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω => walk (sample X ω) k))) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ P * √n * (log n)^(3/4:ℝ) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨k,hk,hac⟩ := hs
  have hm := (measurable_walk k).comp h.toIID.sample_meas
  have : IsProbabilityMeasure (μ.map (fun ω => walk (sample X ω) k)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨σ,hle,hp,hv⟩ := hac.clip
  exact Spread.upper_of_dominated h hk hle hp hv

#print axioms spread_out_upper
end KiwiLean.P5a.Renewal
