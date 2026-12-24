import KiwiLean.R398.RadialEnergy

/-!
# First-derivative bounds including the singular right endpoint

On the left half the increasing density cancels out of the integrated
divergence equation. On the right Jordan's sine inequality gives an
explicit integrable singularity of order two thirds.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

def edgeConstant : ℝ := 2*π * π^(2/3:ℝ)

theorem edgeConstant_pos : 0 < edgeConstant := by unfold edgeConstant;positivity

theorem sine_nonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) (2*π)) : 0 ≤ Real.sin (x/2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) (by linarith [h.2])

theorem density_nonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) (2*π)) : 0 ≤ density x :=
  Real.rpow_nonneg (sine_nonneg h) _

theorem density_le_one {x : ℝ} (h : x ∈ Icc (0:ℝ) (2*π)) : density x ≤ 1 :=
  Real.rpow_le_one (sine_nonneg h) (Real.sin_le_one _) (by norm_num)

theorem density_right {x : ℝ} (h : x ∈ Ico π (2*π)) :
    ((2*π-x)/π)^(2/3:ℝ) ≤ density x := by
  obtain ⟨a,b⟩ := h
  have bound := Real.mul_le_sin (by linarith : 0 ≤ π-x/2) (by linarith : π-x/2 ≤ π/2)
  rw [Real.sin_pi_sub] at bound
  apply Real.rpow_le_rpow (div_nonneg (by linarith) Real.pi_pos.le) _ (by norm_num)
  rw [show (2*π-x)/π = 2/π*(π-x/2) by field_simp]
  exact bound

theorem flux_integral (s : ℂ) {x : ℝ} (h : x ∈ Ico (0:ℝ) (2*π)) :
    (∫ t in (0:ℝ)..x, fluxRate s t) = flux s x := by
  have sub : Icc (0:ℝ) x ⊆ Ico (0:ℝ) (2*π) := fun _ h' => ⟨h'.1,h'.2.trans_lt h.2⟩
  have step := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1 ((flux_continuous s).mono sub)
    (fun t ht => flux_deriv s ⟨ht.1,ht.2.trans h.2⟩) ((fluxRate_continuous s).intervalIntegrable _ _)
  simpa only [flux,first_zero,mul_zero,sub_zero] using step

theorem flux_bound {s : ℂ} (lo : 0 ≤ s.re) {x C : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π))
    (major : ∀ t ∈ Icc 0 x, density t ≤ C) :
    density x * ‖first s x‖ ≤ C * ‖s‖ * x := by
  have nn := (density_pos h).le
  have step (t : ℝ) (ht : t ∈ uIoc (0:ℝ) x) : ‖fluxRate s t‖ ≤ C*‖s‖ := by
    have mem : t ∈ Icc (0:ℝ) x := by rw [← uIcc_of_le h.1.le];exact uIoc_subset_uIcc ht
    have r : t ∈ Icc (0:ℝ) (2*π) := ⟨mem.1,mem.2.trans h.2.le⟩
    rw [fluxRate,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (density_nonneg r),Complex.norm_ofNat]
    have a := mul_le_of_le_one_right (mul_nonneg (density_nonneg r) (norm_nonneg s))
      (value_norm lo r)
    linarith only [a,mul_le_mul_of_nonneg_right (major t mem) (norm_nonneg s),
      mul_nonneg (density_nonneg r) (norm_nonneg s)]
  have result := intervalIntegral.norm_integral_le_of_norm_le_const step
  rw [flux_integral s (Ioo_subset_Ico_self h),flux,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg nn,sub_zero,abs_of_pos h.1] at result
  exact result

theorem first_small {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Icc (0:ℝ) π) :
    ‖first s x‖ ≤ ‖s‖ * x := by
  obtain ⟨a,b⟩ := h
  rcases a.eq_or_lt with rfl|a
  · simp [first_zero]
  have hx : x ∈ Ioo (0:ℝ) (2*π) := ⟨a,by linarith [Real.pi_pos]⟩
  apply le_of_mul_le_mul_left _ (density_pos hx)
  rw [← mul_assoc]
  apply flux_bound lo hx
  intro t ht
  apply Real.rpow_le_rpow (sine_nonneg ⟨ht.1,ht.2.trans hx.2.le⟩) _ (by norm_num)
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith)
    (by linarith [ht.2])

theorem first_large {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Ico π (2*π)) :
    ‖first s x‖ ≤ edgeConstant * ‖s‖ * (2*π-x)^(-(2/3:ℝ)) := by
  have hx : x ∈ Ioo (0:ℝ) (2*π) := ⟨Real.pi_pos.trans_le h.1,h.2⟩
  have d := sub_pos.mpr h.2
  have b := flux_bound lo hx (C := 1) (fun _ ht => density_le_one ⟨ht.1,ht.2.trans h.2.le⟩)
  have f := (mul_le_mul_of_nonneg_right (density_right h) (norm_nonneg (first s x))).trans b
  rw [Real.div_rpow d.le Real.pi_pos.le,div_mul_eq_mul_div,one_mul] at f
  have p := Real.rpow_pos_of_pos Real.pi_pos (2/3:ℝ)
  rw [div_le_iff₀ p] at f
  rw [edgeConstant,Real.rpow_neg d.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos d _)]
  linarith only [f,mul_le_mul_of_nonneg_right h.2.le (mul_nonneg (norm_nonneg s) p.le)]

end
end KiwiLean.R398.Arm.Transform.Radial
