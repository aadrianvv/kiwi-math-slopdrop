import KiwiLean.P4e.LastZeroUpper

/-! The direction of the increment comparison is obtained by restricting
a sample path to an earlier compact interval and rescaling. There is no
change from a weak sign test to a strict one in this proof. -/
namespace KiwiLean.P4e
open Set MeasureTheory ProbabilityTheory KiwiLean.P4b Real
open scoped unitInterval
noncomputable section

structure Shrink where
  a : ℝ
  pos : 0 < a
  le : a ≤ 1

namespace Shrink
variable (c : Shrink) {H : ℝ}

def time : C(I,I) :=
  ⟨fun t ↦ ⟨c.a*t, mul_nonneg c.pos.le t.2.1,
     (mul_le_of_le_one_left t.2.1 c.le).trans t.2.2⟩,by fun_prop⟩

def rescaled (H : ℝ) : Trajectory →L[ℝ] Trajectory :=
  (c.a ^ H)⁻¹ • c.time.compCLM ℝ ℝ

theorem rescaled_apply (H : ℝ) (f : Trajectory) (t : I) :
    c.rescaled H f t = (c.a ^ H)⁻¹ * f (c.time t) := rfl

theorem rescaled_law (F : FBM H) :
    F.μ.map (fun ω ↦ c.rescaled H (F.block 1 ω)) = F.μ.map (F.block 1) := by
  apply gaussian_paths_eq ((F.block_law 1).map_fun (c.rescaled H)) (F.block_law 1)
  · intro s
    simp [rescaled_apply, integral_const_mul,block_center]
  · intro s t
    simp_rw [rescaled_apply, mul_mul_mul_comm (c.a^H)⁻¹ _ (c.a^H)⁻¹]
    rw [integral_const_mul,block_second,block_second]
    change (c.a^H)⁻¹ * (c.a^H)⁻¹ * fractionalCov H (c.a*s) (c.a*t) = _
    have ha := c.pos
    unfold fractionalCov
    rw [← mul_sub, abs_mul,abs_of_pos ha, Real.mul_rpow ha.le s.2.1,
      Real.mul_rpow ha.le t.2.1,Real.mul_rpow ha.le (abs_nonneg _),
      show c.a^(2*H) = (c.a^H)^2 by rw [two_mul,Real.rpow_add ha,pow_two]]
    have hp := Real.rpow_pos_of_pos ha H
    field_simp

theorem zero_at (H : ℝ) (f : Trajectory) (z : I) :
    c.rescaled H f z = 0 ↔ f (c.time z) = 0 := by
  rw [rescaled_apply,mul_eq_zero,or_iff_right (inv_ne_zero (rpow_pos_of_pos c.pos H).ne')]

theorem last_in_window (H : ℝ) (f : Trajectory) {u v : ℝ}
    (hu : 0 < u) (hv : u ≤ v) (hv' : v ≤ 1)
    (hf : lastZero f ∈ Ico (c.a*u) (c.a*v)) : lastZero (c.rescaled H f) ∈ Ico u v := by
  have hv₀ := hu.trans_le hv
  constructor
  · obtain ⟨t,ht,ht0⟩ := (lastZero_ge_iff (mul_pos c.pos hu) f).mp hf.1
    have htle : (t:ℝ) ≤ lastZero f := le_csSup (compact_zeroTimes f).bddAbove ⟨t,ht0,rfl⟩
    have ha : (t:ℝ) ≤ c.a := htle.trans
      (hf.2.le.trans (mul_le_of_le_one_right c.pos.le hv'))
    let z : I := ⟨(t:ℝ)/c.a,div_nonneg t.2.1 c.pos.le,(div_le_one c.pos).mpr ha⟩
    have he : c.time z = t := Subtype.ext (mul_div_cancel₀ _ c.pos.ne')
    refine (lastZero_ge_iff hu _).mpr ⟨z, (le_div_iff₀' c.pos).mpr ht, ?_⟩
    rw [zero_at,he,ht0]
  · by_contra! h
    obtain ⟨z,hz,h0⟩ := (lastZero_ge_iff hv₀ _).mp h
    have hz' : c.a*v ≤ (c.time z:ℝ) := mul_le_mul_of_nonneg_left hz c.pos.le
    exact hf.2.not_ge ((lastZero_ge_iff (mul_pos c.pos hv₀) f).mpr
      ⟨c.time z,hz',(c.zero_at H f z).mp h0⟩)
end Shrink

variable {H : ℝ} (F : FBM H)

def before (z : ℝ) := F.μ.real {ω | lastZero (F.block 1 ω) < z}

theorem before_mono : Monotone (before F) := by
  intro x y h
  exact measureReal_mono (fun _ hx ↦ lt_of_lt_of_le hx h)

theorem before_diff {a b : ℝ} (hab : a ≤ b) :
    before F b - before F a =
      F.μ.real {ω | lastZero (F.block 1 ω) ∈ Ico a b} := by
  let Z := lastZero ∘ F.block 1
  have hm := measurable_lastZero.comp (F.block_measurable 1)
  have he : {ω | Z ω ∈ Ico a b} = (Z ⁻¹' Iio b) \ (Z ⁻¹' Iio a) := by
    ext ω
    simp [and_comm]
  change F.μ.real (Z ⁻¹' Iio b) - F.μ.real (Z ⁻¹' Iio a) = F.μ.real {ω | Z ω ∈ Ico a b}
  rw [he,measureReal_sdiff (preimage_mono (Iio_subset_Iio hab)) (measurableSet_Iio.preimage hm)]

theorem increasing_log_difference (s t h : ℝ) (hst : s ≤ t) (hh : 0 ≤ h) (ht : t+h ≤ 0) :
    before F (exp (s+h)) - before F (exp s) ≤ before F (exp (t+h)) - before F (exp t) := by
  let c : Shrink := ⟨exp (s-t), exp_pos _,exp_le_one_iff.mpr (sub_nonpos.mpr hst)⟩
  have h₀ : c.a*exp t = exp s := by
    change exp (s-t)*exp t = _
    rw [← exp_add,sub_add_cancel]
  have h₁ : c.a*exp (t+h) = exp (s+h) := by
    rw [exp_add,← mul_assoc,h₀,exp_add]
  rw [before_diff F (exp_le_exp.mpr (by linarith : s ≤ s+h)),
      before_diff F (exp_le_exp.mpr (by linarith : t ≤ t+h)),← h₀,← h₁]
  let S := lastZero ⁻¹' Ico (exp t) (exp (t+h))
  have hs : MeasurableSet S := measurableSet_Ico.preimage measurable_lastZero
  have hme : Measurable (fun ω ↦ c.rescaled H (F.block 1 ω)) :=
    (c.rescaled H).measurable.comp (F.block_measurable 1)
  change _ ≤ F.μ.real (F.block 1 ⁻¹' S)
  rw [← map_measureReal_apply (F.block_measurable 1) hs,← c.rescaled_law F,
    map_measureReal_apply hme hs]
  refine measureReal_mono ?_
  exact fun ω hω ↦ c.last_in_window H _ (exp_pos _) (exp_le_exp.mpr (by linarith))
    (exp_le_one_iff.mpr ht) hω

#print axioms Shrink.rescaled_law
#print axioms increasing_log_difference
end
end KiwiLean.P4e
