import KiwiLean.P4a.CausalLoad

/-! A finite-energy shift of just the first driving noise on (s,s+t).
The complete isonormal inner product reduces to a single convolution. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section

def shortWave (s t : ℝ) (w : ℝ → ℝ) :=
  (Ioo s (s+t)).indicator (fun y ↦ w (y-s))

variable {s t x : ℝ} {w : ℝ → ℝ}

theorem shortWave_mem (s t : ℝ) (hw : Continuous w) :
    MemLp (shortWave s t w) 2 volume := by
  apply (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
  have hm : Continuous (fun y ↦ w (y-s)) := hw.comp (continuous_id.sub continuous_const)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact ((hm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

def oneNoise (s t : ℝ) (hw : Continuous w) : Driving :=
  lp.single 2 0 ((shortWave_mem s t hw).toLp _)

theorem oneNoise_integral (u : Causal) (s : ℝ) (hw : Continuous w) (hx : x ∈ Icc 0 t) :
    ⟪u.load (s+x),oneNoise s t hw⟫ = ∫ y in 0..x, u.pulse 0 (x-y) * w y := by
  rw [oneNoise,lp.inner_single_right,L2.inner_def]
  have hi : (∫ y, ⟪(u.load (s+x) 0) y,((shortWave_mem s t hw).toLp _) y⟫) =
      ∫ y, past (u.pulse 0) (s+x) y * shortWave s t w y := by
    apply integral_congr_ae
    filter_upwards [u.coord_ae (s+x) 0,MemLp.coeFn_toLp (shortWave_mem s t hw)]
      with y h h'
    change ⟪u.coord (s+x) 0 y,_⟫ = _
    rw [h,h',Real.inner_apply,mul_comm]
  rw [hi,← integral_add_left_eq_self (fun y ↦ past (u.pulse 0) (s+x) y * shortWave s t w y) s (μ := volume),
    intervalIntegral.integral_of_le hx.1,integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change past (u.pulse 0) (s+x) (s+y) * shortWave s t w (s+y) =
    (Ioo 0 x).indicator (fun z ↦ u.pulse 0 (x-z) * w z) y
  rw [past,shortWave,show s+x-(s+y) = x-y by ring]
  by_cases hy : y ∈ Ioo 0 x
  · have hy' : s+y ∈ Ioo s (s+t) :=
      ⟨lt_add_of_pos_right _ hy.1,add_lt_add_right (hy.2.trans_le hx.2) _⟩
    rw [indicator_of_mem hy,indicator_of_mem hy',
      indicator_of_mem (show x-y ∈ Ioi 0 from sub_pos.mpr hy.2)]
    simp
  rw [indicator_of_notMem hy]
  by_cases hx' : y < x
  · have hy' : s+y ∉ Ioo s (s+t) :=
      fun h ↦ hy ⟨pos_of_lt_add_right h.1,hx'⟩
    rw [indicator_of_notMem hy',mul_zero]
  rw [indicator_of_notMem (show x-y ∉ Ioi 0 from fun h ↦ hx' (sub_pos.mp h)),zero_mul]

#print axioms oneNoise_integral
end
end KiwiLean.P4a
