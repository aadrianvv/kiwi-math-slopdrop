import KiwiLean.S0012.SpineProbabilistic

/-! A common large charge cutoff for the initial biased state and the
i.i.d. innovation law. Both exponential charge moments tend to one. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem common_charge_cutoff (Q : Measure Ω) [IsProbabilityMeasure Q]
    (P : Measure Ξ) [IsProbabilityMeasure P]
    (X : Ω→ℝ) (Y : Ξ→ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXp : ∀ᵐ ω ∂Q,0≤X ω) (hYp : ∀ᵐ ξ ∂P,0≤Y ξ)
    (b η u : ℝ) (hb : 1<b) (hη : 0<η) (hu : 0<u)
    (hXM : (∫⁻ ω,ENNReal.ofReal ((X ω)^η) ∂Q)≠∞)
    (hYM : (∫⁻ ξ,ENNReal.ofReal ((Y ξ)^η) ∂P)≠∞) :
    ∃ k : ℕ, let A : ℝ := ((k+1:ℕ):ℝ)
      let θ := η*Real.log b
      (∫⁻ ω,chargeExp b A θ (X ω) ∂Q)≤2 ∧
      (∫⁻ ξ,chargeExp b A θ (Y ξ) ∂P)≤ENNReal.ofReal (Real.exp (θ*u/2)) := by
  let θ := η*Real.log b
  have hp : 0<θ := mul_pos hη (Real.log_pos hb)
  have he : (1:ℝ≥0∞)<ENNReal.ofReal (Real.exp (θ*u/2)) := by
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hXlim := charge_moment_tendsto Q X hX hXp b 1 η hb (by norm_num) hη (by simpa using hXM)
  have hYlim := charge_moment_tendsto P Y hY hYp b 1 η hb (by norm_num) hη (by simpa using hYM)
  have HX : ∀ᶠ n : ℕ in atTop,(∫⁻ ω,chargeExp b ((n+1:ℕ):ℝ) θ (X ω) ∂Q)<2 := by
    have H := hXlim.eventually (gt_mem_nhds (by norm_num : (1:ℝ≥0∞)<2))
    simpa [chargeExp,θ] using H
  have HY : ∀ᶠ n : ℕ in atTop,(∫⁻ ξ,chargeExp b ((n+1:ℕ):ℝ) θ (Y ξ) ∂P)<
      ENNReal.ofReal (Real.exp (θ*u/2)) := by
    have H := hYlim.eventually (gt_mem_nhds he)
    simpa [chargeExp,θ] using H
  obtain ⟨k,hkX,hkY⟩ := (HX.and HY).exists
  exact ⟨k,hkX.le,hkY.le⟩

#print axioms common_charge_cutoff
end
end KiwiLean.S0012
