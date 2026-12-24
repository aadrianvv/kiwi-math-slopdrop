import KiwiLean.P4a.SuperDensity
import KiwiLean.P4a.DominatedLaw

/-! Interpolation for dominated endpoint measures. With d = dρ/dμ,
compare the L¹ and L^(p−1) norms of d under ρ itself. This gives
the power (p−2)/(2(p−1)) in the L²(μ) bound, even for zero mass. -/
namespace KiwiLean.P4a
open Set MeasureTheory Measure Filter Real
open scoped ENNReal
noncomputable section

variable {E : Type} [MeasurableSpace E] {μ ν ρ : Measure E}

private theorem rn_interpolate [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {p : ℝ} (hp : 2 < p) (hρ : ρ ≪ μ)
    {G : E → ℝ≥0∞} (hG : ρ.rnDeriv μ ≤ᵐ[μ] G) :
    eLpNorm (fun x ↦ (ρ.rnDeriv μ x).toReal) 2 μ ≤
      ((∫⁻ x, (G x)^p ∂μ)^(1/(p-1)) * (ρ univ)^(1 - 1/(p-1)))^(1/2 : ℝ) := by
  let d := ρ.rnDeriv μ
  have hd : Measurable d := measurable_rnDeriv _ _
  have hs : 1 ≤ p-1 := by linarith
  have hr : 0 < p-1 := by linarith
  have hc := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := ρ)
    (by norm_num : (0:ℝ) < 1) hs hd.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm,enorm_eq_self,
    ENNReal.rpow_one,div_one] at hc
  have hl : (∫⁻ x, d x ^ (p-1) ∂ρ) ≤ ∫⁻ x, G x ^ p ∂μ := by
    rw [← lintegral_rnDeriv_mul hρ (hd.pow_const (p-1)).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hG] with x hx
    have hh : d x * d x ^ (p-1) = d x ^ p := by
      have ha := ENNReal.rpow_add_of_nonneg (x := d x) 1 (p-1) zero_le_one hr.le
      rwa [show 1+(p-1) = p by ring,ENNReal.rpow_one,eq_comm] at ha
    exact hh.trans_le (ENNReal.rpow_le_rpow hx (by linarith))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hd.ennreal_toReal.aestronglyMeasurable,ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  calc
    _ ≤ ∫⁻ x, d x * d x ∂μ := by
      apply lintegral_mono
      intro x
      simp only [Real.enorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.rpow_two,sq]
      exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    _ = ∫⁻ x, d x ∂ρ := lintegral_rnDeriv_mul hρ hd.aemeasurable
    _ ≤ _ := hc.trans (mul_le_mul' (ENNReal.rpow_le_rpow hl (by positivity)) le_rfl)

theorem SuperDensity.interpolation [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : SuperDensity μ ν) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ρ : Measure E, ρ ≤ ν →
      (eLpNorm (fun x ↦ (ρ.rnDeriv μ x).toReal) 2 μ).toReal ≤ C*(ρ.real univ)^δ := by
  obtain ⟨p,hp,g,hg,hi,_,hν⟩ := h
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p-1 := by linarith
  have hp₂ : 0 < 1 - 1/(p-1) := sub_pos.mpr ((div_lt_iff₀ hp₁).mpr (by linarith))
  let B := ∫⁻ x, ‖g x‖ₑ ^ p ∂μ
  have hB : B ≠ ∞ := by
    have ht := (hi.integrable_enorm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne'
      ENNReal.ofReal_ne_top).2
    simpa only [HasFiniteIntegral,enorm_eq_self,ENNReal.toReal_ofReal hp₀.le,
      B,lt_top_iff_ne_top] using ht
  let D := B^(1/(p-1))
  have hD : D ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB).ne
  let δ := (1 - 1/(p-1))*(1/2 : ℝ)
  refine ⟨(D^(1/2 : ℝ)).toReal + 1,δ,by positivity,by unfold δ; positivity,?_⟩
  intro ρ hle
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hle
  have hρ : ρ ≪ μ := (absolutelyContinuous_of_le hle).trans (by
    rw [hν]; exact withDensity_absolutelyContinuous _ _)
  have he : ρ.rnDeriv μ ≤ᵐ[μ] (fun x ↦ ENNReal.ofReal (g x)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_rnDeriv _ _) ?_
    intro A hA _
    rw [← withDensity_apply _ hA]
    rw [← withDensity_apply _ hA,withDensity_rnDeriv_eq _ _ hρ,← hν]
    exact hle A
  have he' : ρ.rnDeriv μ ≤ᵐ[μ] (fun x ↦ ‖g x‖ₑ) := by
    filter_upwards [he] with x hx
    exact hx.trans (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hr := rn_interpolate hp hρ he'
  have hf : (D * (ρ univ)^(1 - 1/(p-1)))^(1/2 : ℝ) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hD
      (ENNReal.rpow_lt_top_of_nonneg hp₂.le (measure_ne_top ρ _)).ne)).ne
  refine (ENNReal.toReal_mono hf hr).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.rpow_mul (ρ univ),ENNReal.toReal_mul,← ENNReal.toReal_rpow (ρ univ)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)

#print axioms SuperDensity.interpolation
end
end KiwiLean.P4a
