import KiwiLean.R398.CardyChart

/-!
# Translating the tip: the first two directional derivatives

For the common shift of all three offsets we compute the derivative
of the cross ratio, then its logarithmic beta weight. This gives
Φ_W = a and Φ_WW = 2 a k without invoking a diffusion limit.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

def shift (z : Triple) (t : ℝ) := z - t • (1 : Triple)

theorem half_cot {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (fun y : ℝ => cot (y/2)) (-(1+cot (x/2)^2)/2) x := by
  apply (Radial.cot_deriv h).congr_deriv
  have p := Radial.sine_pos h
  rw [Radial.slopeCot,cot_eq_cos_div_sin]
  field_simp
  nlinarith [sin_sq_add_cos_sq (x/2)]

theorem shift_coordinate (z : Triple) (t : ℝ) (i : Fin 3) : shift z t i = z i - t := by
  simp [shift]

@[simp] theorem shift_zero (z : Triple) : shift z 0 = z := by simp [shift]

theorem shift_mark {z : Triple} {t : ℝ} (h : shift z t ∈ chart) (i : Fin 3) :
    HasDerivAt (fun x => field (shift z x) i) ((1+field (shift z t) i ^ 2)/2) t := by
  have d : HasDerivAt (fun x => shift z x i) (-1) t := by
    simp_rw [shift_coordinate]
    exact (hasDerivAt_id' t).const_sub _
  apply ((half_cot (h.1 i)).comp t d).congr_deriv
  rw [field]
  ring

theorem shift_ratio {z : Triple} {t : ℝ} (h : shift z t ∈ chart) :
    HasDerivAt (ratio ∘ shift z) (speed (shift z t)) t := by
  have b : HasDerivAt (B ∘ shift z) ((1+B (shift z t)^2)/2) t := shift_mark h 0
  have c : HasDerivAt (C ∘ shift z) ((1+C (shift z t)^2)/2) t := shift_mark h 1
  have d : HasDerivAt (D ∘ shift z) ((1+D (shift z t)^2)/2) t := shift_mark h 2
  have p := denom_pos h
  apply ((c.sub d).div (b.sub d) p.ne').congr_deriv
  simp only [Pi.sub_apply,Function.comp_apply,speed,ratio]
  field_simp
  ring

theorem shift_Phi {z : Triple} {t : ℝ} (h : shift z t ∈ chart) :
    HasDerivAt (Phi ∘ shift z) (a (shift z t)) t :=
  (G_deriv (ratio_range h)).comp t (shift_ratio h)

theorem shift_speed {z : Triple} {t : ℝ} (h : shift z t ∈ chart) :
    HasDerivAt (speed ∘ shift z) (speed (shift z t) * C (shift z t)) t := by
  have b : HasDerivAt (B ∘ shift z) ((1+B (shift z t)^2)/2) t := shift_mark h 0
  have c : HasDerivAt (C ∘ shift z) ((1+C (shift z t)^2)/2) t := shift_mark h 1
  apply (((shift_ratio h).mul (c.sub b)).div_const 2).congr_deriv
  simp only [Pi.sub_apply,Function.comp_apply,speed]
  ring

theorem shift_product {z : Triple} {t : ℝ} (h : shift z t ∈ chart) :
    HasDerivAt (fun x => ratio (shift z x) * (1-ratio (shift z x)))
      (ratio (shift z t) * (1-ratio (shift z t)) *
        (2*C (shift z t)- B (shift z t)-D (shift z t)) / 2) t := by
  have p := denom_pos h
  have r := shift_ratio h
  apply (r.mul (r.const_sub 1)).congr_deriv
  simp only [Function.comp_apply,speed,ratio]
  field_simp
  ring

theorem shift_density {z : Triple} {t : ℝ} (h : shift z t ∈ chart) :
    HasDerivAt (fun x => density (ratio (shift z x)))
      (density (ratio (shift z t)) * (B (shift z t)+D (shift z t)-2*C (shift z t))/3) t := by
  have p := positive (ratio_range h)
  have aa := area_pos
  have rp := (ratio_range h).1
  have cp := sub_pos.mpr (ratio_range h).2
  apply (((shift_product h).rpow_const (p := (-2/3:ℝ)) (Or.inl p.ne')).div_const area).congr_deriv
  rw [rpow_sub_one p.ne',density,kernel]
  field_simp
  ring

theorem shift_a {z : Triple} {t : ℝ} (h : shift z t ∈ chart) :
    HasDerivAt (a ∘ shift z) (curvature (shift z t)) t := by
  apply ((shift_density h).mul (shift_speed h)).congr_deriv
  simp only [Function.comp_apply,curvature,a,k]
  ring

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
