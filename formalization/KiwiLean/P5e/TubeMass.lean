import KiwiLean.P5e.HeatKernel

/-! A uniform quadratic minorization for bounded planar targets. -/
namespace KiwiLean.P5e.Tube
open MeasureTheory ProbabilityTheory Real
noncomputable section

def floorPDF (L : ℝ) := gaussianPDFReal 0 (1:ℝ).toNNReal (L+1)

theorem floor_pos (L : ℝ) : 0 < floorPDF L := gaussianPDFReal_pos _ _ _ (by simp)

theorem interval_mass {x L r : ℝ} (hx : |x| ≤ L) (hr : 0 < r) (hu : r ≤ 1) :
    floorPDF L * r ≤ (normal 1).real (Set.Icc x (x+r)) := by
  let I := Set.Icc x (x+r)
  have he (y : ℝ) (hy : y ∈ I) : floorPDF L ≤ gaussianPDFReal 0 (1:ℝ).toNNReal y := by
    have hh : |y| ≤ L+1 := by
      obtain ⟨hl,hh⟩ := abs_le.mp hx
      exact abs_le.mpr ⟨by linarith only [hl,hy.1],by linarith only [hh,hy.2,hu]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    unfold floorPDF gaussianPDFReal
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    simp only [sub_zero]
    exact div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity)
  have hh := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
    (isCompact_Icc.measure_lt_top.ne) he (integrable_gaussianPDFReal _ _).integrableOn
  have hv : volume.real I = r := by
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr.le),add_sub_cancel_left]
  rw [hv] at hh
  rw [measureReal_def,normal,gaussianReal_apply_eq_integral _ (by simp),
    ENNReal.toReal_ofReal ((mul_pos (floor_pos L) hr).le.trans hh)]
  exact hh

theorem square_mass {x : Plane} {L r : ℝ} (hx : ‖x‖ ≤ L) (hr : 0 < r) (hu : r ≤ 1) :
    (floorPDF L*r)^2 ≤ (planar 1).real {y | ‖y-x‖ ≤ r} := by
  let I := Set.Icc x.1 (x.1+r)
  let J := Set.Icc x.2 (x.2+r)
  have hs : I ×ˢ J ⊆ {y | ‖y-x‖ ≤ r} := by
    rintro y ⟨⟨hl,hu'⟩,⟨hl',hu''⟩⟩
    change ‖y-x‖ ≤ r
    rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr hl')]
    exact ⟨by linarith,by linarith⟩
  have hx₁ := (norm_fst_le x).trans hx
  have hx₂ := (norm_snd_le x).trans hx
  rw [Real.norm_eq_abs] at hx₁ hx₂
  refine le_trans ?_ (measureReal_mono hs (measure_ne_top (planar 1) _))
  rw [sq,measureReal_def,planar,Measure.prod_prod,ENNReal.toReal_mul]
  exact mul_le_mul (interval_mass hx₁ hr hu) (interval_mass hx₂ hr hu)
    (mul_pos (floor_pos _) hr).le ENNReal.toReal_nonneg

#print axioms square_mass
end
end KiwiLean.P5e.Tube