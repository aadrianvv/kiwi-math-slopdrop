import KiwiLean.P4e.ZeroDensity

/-! A pair of elementary inequalities for the weighted interval mass.
These keep the monotone quantity z*f(z), not f(z), in the comparison. -/
namespace KiwiLean.P4e
open Filter Set ProbabilityTheory MeasureTheory KiwiLean.P4b Real
open scoped Topology
noncomputable section

variable {H : ℝ} (F : FBM H)

theorem weighted_density_mono {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    a * zeroDensity F a ≤ b * zeroDensity F b := by
  have hb₀ := ha.trans_le hab
  unfold zeroDensity
  rw [mul_left_comm a, mul_inv_cancel₀ ha.ne',mul_one,mul_left_comm b,mul_inv_cancel₀ hb₀.ne',mul_one]
  exact flux_mono F (log_neg ha (hab.trans_lt hb)) (log_neg hb₀ hb) (log_le_log ha hab)

theorem density_flux {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    a * zeroDensity F a * (b-a) ≤ b * (before F b-before F a) ∧
    a * (before F b-before F a) ≤ b * zeroDensity F b * (b-a) := by
  have hI := density_integrable F ha hb hab
  have h₁ : (∫ _ in a..b, a * zeroDensity F a) ≤ (∫ z in a..b, b * zeroDensity F z) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const (hI.const_mul b) ?_
    intro z hz
    have hz' := hz.2.trans_lt hb
    exact (weighted_density_mono F ha hz' hz.1).trans
      (mul_le_mul_of_nonneg_right hz.2 (zeroDensity_nonneg F (ha.trans_le hz.1) hz'))
  have h₂ : (∫ z in a..b, a * zeroDensity F z) ≤ (∫ _ in a..b, b * zeroDensity F b) := by
    refine intervalIntegral.integral_mono_on hab (hI.const_mul a) intervalIntegrable_const ?_
    intro z hz
    have hz₀ := ha.trans_le hz.1
    exact (mul_le_mul_of_nonneg_right hz.1 (zeroDensity_nonneg F hz₀
      (hz.2.trans_lt hb))).trans (weighted_density_mono F hz₀ hb hz.2)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    density_integral F ha hb hab,← before_diff F hab,smul_eq_mul,mul_comm (b-a)] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem tail_before (x : ℝ) : lastZeroTail F x = 1 - before F (1-x) := by
  let Z := lastZero ∘ F.block 1
  have he : {ω | 1-x ≤ Z ω} = (Z ⁻¹' Iio (1-x))ᶜ := by
    ext ω
    simp
  change F.μ.real {ω | 1-x ≤ Z ω} = 1 - F.μ.real (Z ⁻¹' Iio (1-x))
  rw [he,measureReal_compl (measurableSet_Iio.preimage
    (measurable_lastZero.comp (F.block_measurable 1))),probReal_univ]

theorem tail_flux {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    (1-y) * zeroDensity F (1-y) * (y-x) ≤ (1-x) * (lastZeroTail F y - lastZeroTail F x) ∧
    (1-y) * (lastZeroTail F y - lastZeroTail F x) ≤ (1-x) * zeroDensity F (1-x) * (y-x) := by
  have h := density_flux F (sub_pos.mpr hy) (sub_lt_self 1 hx) (sub_le_sub_left hxy _)
  rw [tail_before,tail_before,sub_sub_sub_cancel_left]
  rwa [sub_sub_sub_cancel_left] at h

#print axioms density_flux
#print axioms tail_flux
end
end KiwiLean.P4e
