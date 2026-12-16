import KiwiLean.R398.CardySCCrossRatio

/-!
# Exact beta normalization of the Schwarz–Christoffel primitive

Cubing the two real speeds eliminates all fractional powers.
The scale factor is independent of the fourth marked point.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def scale (b c : ℝ) := 2 * (ss b * ss c * ss (c-b))^(1/3:ℝ) / area

variable {b c t : ℝ}

theorem Separated.scale_pos (h : Separated b c) : 0 < scale b c :=
  div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos
    (mul_pos (mul_pos h.sb h.sc) h.sbc) _)) area_pos

theorem Separated.scale_upper (h : Separated b c) : scale b c ≤ 2 / area := by
  have cmp (t : ℝ) : ss t ≤ 1 := sin_le_one _
  have bound : ss b * ss c * ss (c-b) ≤ 1 :=
    (mul_le_of_le_one_right (mul_pos h.sb h.sc).le (cmp _)).trans
      ((mul_le_of_le_one_right h.sb.le (cmp _)).trans (cmp _))
  have p := mul_pos (mul_pos h.sb h.sc) h.sbc
  unfold scale
  apply div_le_div_of_nonneg_right _ area_pos.le
  exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one p.le bound (by norm_num))

theorem Separated.scale_cube (h : Separated b c) :
    (scale b c)^3 = 8 * (ss b * ss c * ss (c-b)) / area^3 := by
  rw [scale,div_pow,mul_pow,← Real.rpow_mul_natCast (mul_pos (mul_pos h.sb h.sc) h.sbc).le]
  norm_num

theorem density_cube {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    (density y)^3 = ((y*(1-y))^2)⁻¹ / area^3 := by
  rw [density,Cardy.kernel,div_pow,← Real.rpow_mul_natCast (Cardy.positive hy).le]
  norm_num

theorem ss_chord {x : ℝ} (p : x < t) (u : t < x+2*π) :
    dist (direction t) (direction x) = 2*ss (t-x) := by
  rw [chord,abs_of_pos (sine (sub_pos.mpr p) (by linarith))];rfl

theorem Separated.weight_cube (h : Separated b c) (ht : t ∈ Ioo c (2*π)) :
    (weight b c t)^3 =
      ((2*ss t)^2)⁻¹ * ((2*ss (t-b))^2)⁻¹ * ((2*ss (t-c))^2)⁻¹ := by
  have ot := h.left.trans (h.order.trans ht.1)
  rw [weight,integrand,norm_mul,norm_mul,mul_pow,mul_pow,limb_cube,limb_cube,limb_cube,
    ss_chord ot (by linarith [ht.2]),ss_chord (h.order.trans ht.1) (by linarith [h.left,ht.2]),
    ss_chord ht.1 (by linarith [h.left,h.order,ht.2]),sub_zero]

theorem Separated.speed_formula (h : Separated b c) (ht : t ∈ Ioo c (2*π)) :
    scale b c * weight b c t = density (cross b c t) * rate b c t := by
  apply (show Odd (3:ℕ) from ⟨1,rfl⟩).pow_inj.mp
  rw [mul_pow,mul_pow,h.scale_cube,h.weight_cube ht,density_cube (h.cross_range ht),
    h.cross_compl (Ioo_subset_Icc_self ht),cross,rate]
  have pb := h.sb
  have pc := h.sc
  have pbc := h.sbc
  have pt : 0 < ss t := sine (h.left.trans (h.order.trans ht.1)) ht.2
  have pbt := h.sbt (Ioo_subset_Icc_self ht)
  have pct : 0 < ss (t-c) := sine (sub_pos.mpr ht.1) (by linarith [h.left,h.order,ht.2])
  have pa := area_pos
  field_simp
  ring

theorem G_cont : ContinuousOn G (Icc (0:ℝ) 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff' (by finiteness)).mp kernel_integrable)
  rw [uIcc_of_le zero_le_one] at h
  exact h.div_const area

theorem Separated.G_cross_deriv (h : Separated b c) (ht : t ∈ Ioo c (2*π)) :
    HasDerivAt (fun s => G (cross b c s)) (scale b c * weight b c t) t := by
  rw [h.speed_formula ht]
  exact (G_deriv (h.cross_range ht)).comp t (h.cross_deriv ht)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
