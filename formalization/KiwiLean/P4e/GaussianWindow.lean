import KiwiLean.P4e.RangeHit

/-! A uniform normal-density approximation for the conditional interval
of zeros. A Lipschitz bound at zero suffices and only needs a second moment. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory
noncomputable section

def phi : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem phi_pos : 0 < phi := by unfold phi; positivity

theorem pdf_error (x : ℝ) : |gaussianPDFReal 0 1 x - phi| ≤ phi * |x| := by
  have hp := phi_pos
  have hpdf : gaussianPDFReal 0 1 x = phi * Real.exp (-(x^2)/2) := by
    simp [gaussianPDFReal, phi]
  have h : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have h' : 1 - Real.exp (-(x^2)/2) ≤ |x| := by
    rcases le_total 1 |x| with hx|hx
    · linarith [Real.exp_pos (-(x^2)/2)]
    · nlinarith [Real.add_one_le_exp (-(x^2)/2), abs_nonneg x, sq_abs x]
  rw [hpdf, ← mul_sub_one, abs_mul, abs_of_pos hp, abs_of_nonpos (sub_nonpos.mpr h)]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

theorem window_mass_error {u : ℝ} (hu : 0 ≤ u) (f : Trajectory) :
    |sectionMass u f - phi * u * width f| ≤ 2 * phi * u^2 * ‖f‖^2 := by
  have hmass : sectionMass u f = ∫ x in hits u f, gaussianPDFReal 0 1 x := by
    rw [sectionMass, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  have hvol : volume.real (hits u f) = u * width f := by
    have hh : u * peak (-f) - -u * peak f = u * width f := by unfold width; ring
    rw [hits, Real.volume_real_Icc, hh, max_eq_left (mul_nonneg hu (width_nonneg _))]
  have hphi : phi * u * width f = ∫ _ in hits u f, phi := by
    rw [setIntegral_const,hvol,smul_eq_mul]; ring
  have hs : IsCompact (hits u f) := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (hits u f)) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  have hI : IntegrableOn (gaussianPDFReal 0 1) (hits u f) := (integrable_gaussianPDFReal _ _).restrict
  rw [hmass, hphi, ← integral_sub hI (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ in hits u f, phi * (u * ‖f‖) := by
      refine integral_mono_ae ((hI.sub (integrable_const _)).abs) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet (hits u f) from measurableSet_Icc)] with x hx
      apply (pdf_error x).trans
      apply mul_le_mul_of_nonneg_left _ phi_pos.le
      obtain ⟨a,b⟩ := hx
      have h := (le_abs_self _).trans (abs_peak_le (-f))
      rw [norm_neg] at h
      rw [abs_le]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_peak_le f)) hu],
        b.trans (mul_le_mul_of_nonneg_left h hu)⟩
    _ = width f * (u * (phi * (u * ‖f‖))) := by
      rw [setIntegral_const, hvol, smul_eq_mul]; ring
    _ ≤ (2 * ‖f‖) * (u * (phi * (u * ‖f‖))) :=
      mul_le_mul_of_nonneg_right (width_le _) (by have := phi_pos; positivity)
    _ = _ := by ring

#print axioms window_mass_error
end
end KiwiLean.P4e
