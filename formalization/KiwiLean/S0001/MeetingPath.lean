import KiwiLean.S0001.MeetingMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter

namespace KiwiLean.S0001

/-- The nonnegative integrable correlation excess has integral at most H/2
    on the positive half line. Integrating it in either direction from any
    point of a T-block costs at most H. This is equivalent to the triangular
    stationary second-moment estimate but avoids a coordinate change on a
    triangular product domain. -/
theorem collision_row_integral_le (J : ℝ → ℝ) (H T s : ℝ)
    (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) (hJ : Continuous J)
    (hJ0 : ∀ t ≥ 0, 0 ≤ J t) (hint : IntegrableOn J (Ioi (0 : ℝ)))
    (hhalf : ∫ t in Ioi (0 : ℝ), J t ≤ H/2) :
    ∫ t in Ioc (0 : ℝ) T, J |t-s| ≤ H := by
  have hpart : ∀ u ≥ 0, (∫ t in (0 : ℝ)..u, J t) ≤ H/2 := by
    intro u hu
    rw [intervalIntegral.integral_of_le hu]
    apply le_trans _ hhalf
    apply setIntegral_mono_set hint
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hJ0 t ht.le
    · exact Filter.Eventually.of_forall fun t ht => ht.1
  have hcont : Continuous fun t : ℝ => J |t-s| := hJ.comp (continuous_id.sub continuous_const).abs
  rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s T)]
  have hleft : (∫ t in (0 : ℝ)..s, J |t-s|) = ∫ t in (0 : ℝ)..s, J t := calc
    _ = ∫ t in (0 : ℝ)..s, J (s-t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      change J |t-s| = J (s-t)
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left J s]; simp
  have hright : (∫ t in s..T, J |t-s|) = ∫ t in (0 : ℝ)..T-s, J t := calc
    _ = ∫ t in s..T, J (t-s) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.2] at ht
      change J |t-s| = J (t-s)
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_right J s]; simp
  rw [hleft,hright]
  linarith [hpart s hs.1, hpart (T-s) (sub_nonneg.mpr hs.2)]

/-- Expected occupation of one block and its second moment, for a bounded
    jointly measurable stationary collision process. The only probabilistic
    inputs are its one- and two-time moment identities. The bound is derived
    by Bochner Fubini, not asserted as a hypothesis. -/
theorem stationary_collision_block {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ℝ × Ω → ℝ) (J : ℝ → ℝ) (T H B : ℝ) (A : Set Ω)
    (hT : 0 < T) (hH : H ≤ T) (hZ : Measurable Z)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZB : ∀ x, Z x ≤ B)
    (hJ : Continuous J) (hJ0 : ∀ t ≥ 0, 0 ≤ J t)
    (hint : IntegrableOn J (Ioi (0 : ℝ))) (hhalf : ∫ t in Ioi (0 : ℝ), J t ≤ H/2)
    (hm : ∀ t ∈ Icc 0 T, ∫ ω, Z (t,ω) ∂μ = 1)
    (hc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫ ω, Z (s,ω) * Z (t,ω) ∂μ = 1 + J |t-s|)
    (hA : MeasurableSet A) (hA0 : ∀ ω ∉ A, ∀ t ∈ Icc 0 T, Z (t,ω) = 0) :
    1/2 ≤ μ.real A := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let L : Ω → ℝ := fun ω => ∫ t, Z (t, ω) ∂ν
  have hZi : Integrable Z (ν.prod μ) := Integrable.of_bound hZ.aestronglyMeasurable B <|
    Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hZ0 x)]; exact hZB x
  have hL : Integrable L μ := hZi.integral_prod_right
  have hLmean : ∫ ω, L ω ∂μ = T := by
    rw [show (∫ ω, L ω ∂μ) = ∫ t, ∫ ω, Z (t,ω) ∂μ ∂ν from
      (integral_prod_symm Z hZi).symm.trans (integral_prod Z hZi)]
    have heq : (fun t => ∫ ω, Z (t,ω) ∂μ) =ᵐ[ν] fun _ => 1 := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hm t ⟨ht.1.le,ht.2⟩
    rw [integral_congr_ae heq, integral_const, smul_eq_mul, mul_one]
    simp [ν, measureReal_def, Real.volume_Ioc, hT.le]
  let F : (ℝ × ℝ) × Ω → ℝ := fun x => Z (x.1.1,x.2) * Z (x.1.2,x.2)
  have hF : Measurable F :=
    (hZ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hZ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hFi : Integrable F ((ν.prod ν).prod μ) := Integrable.of_bound hF.aestronglyMeasurable (B^2) <|
    Eventually.of_forall fun x => by
      dsimp [F]
      rw [abs_of_nonneg (mul_nonneg (hZ0 _) (hZ0 _)), pow_two]
      exact mul_le_mul (hZB _) (hZB _) (hZ0 _) ((hZ0 (x.1.1,x.2)).trans (hZB _))
  have hinner : ∀ ω, (∫ x, F (x,ω) ∂ν.prod ν) = (L ω)^2 := by
    intro ω
    change (∫ x : ℝ × ℝ, Z (x.1,ω) * Z (x.2,ω) ∂ν.prod ν) = (∫ t, Z (t,ω) ∂ν)^2
    rw [integral_prod_mul (fun t => Z (t,ω)) (fun t => Z (t,ω)), pow_two]
  have hL2 : Integrable (fun ω => (L ω)^2) μ := by
    simpa only [hinner] using hFi.integral_prod_right
  let C : ℝ × ℝ → ℝ := fun x => ∫ ω, F (x,ω) ∂μ
  have hCi : Integrable C (ν.prod ν) := hFi.integral_prod_left
  have hsecond : (∫ ω, (L ω)^2 ∂μ) = ∫ s, ∫ t, C (s,t) ∂ν ∂ν := by
    simp_rw [← hinner]
    exact (integral_prod_symm F hFi).symm.trans ((integral_prod F hFi).trans (integral_prod C hCi))
  have hrow : ∀ s ∈ Ioc 0 T, (∫ t, C (s,t) ∂ν) ≤ T+H := by
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
    have heq : (fun t => C (s,t)) =ᵐ[ν] fun t => 1+J |t-s| := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hc s hs' t ⟨ht.1.le, ht.2⟩
    rw [integral_congr_ae heq]
    have hcont : Continuous fun t : ℝ => J |t-s| := hJ.comp (continuous_id.sub continuous_const).abs
    have hconti : Integrable (fun t : ℝ => J |t-s|) ν := (hcont.intervalIntegrable 0 T).1
    rw [integral_add (integrable_const _) hconti, integral_const, smul_eq_mul, mul_one]
    have hh := collision_row_integral_le J H T s hT.le hs' hJ hJ0 hint hhalf
    have hlen : ν.real univ = T := by simp [ν, measureReal_def, Real.volume_Ioc, hT.le]
    rwa [hlen, add_le_add_iff_left]
  have hsecond_le : (∫ ω, (L ω)^2 ∂μ) ≤ 2*T^2 := by
    rw [hsecond]
    have hh : ∀ᵐ s ∂ν, (∫ t, C (s,t) ∂ν) ≤ T+H := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      exact hrow s hs
    have hb := integral_mono_ae hCi.integral_prod_left (integrable_const _) hh
    rw [integral_const, smul_eq_mul] at hb
    have hlen : ν.real univ = T := by simp [ν, measureReal_def, Real.volume_Ioc, hT.le]
    rw [hlen] at hb
    nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hH)]
  have hzero : ∀ ω ∉ A, L ω = 0 := by
    intro ω hω
    unfold L
    have heq : (fun t => Z (t,ω)) =ᵐ[ν] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hA0 ω hω t ⟨ht.1.le,ht.2⟩
    rw [integral_congr_ae heq, integral_zero]
  exact meeting_event_probability_of_two_moments μ L A T hT hA hzero hL hL2 hLmean hsecond_le

end KiwiLean.S0001
