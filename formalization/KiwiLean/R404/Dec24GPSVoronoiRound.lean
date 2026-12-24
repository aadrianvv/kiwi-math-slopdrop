import KiwiLean.R404.Dec23EuclideanCellCoordinates
import Mathlib.Algebra.Order.Round

/-! Isolated elementary lattice geometry used by the physical R404 chunk. -/
noncomputable section
open Set Metric
namespace KiwiLean.R404.Triangular.FiniteHexChart
private theorem scaledEquilateral_coord_zero (R : ℝ) (z : Site) :
    scaledEquilateral R z 0 = R⁻¹*((z.1:ℝ)+(z.2:ℝ)/2) := by
  simp [scaledEquilateral,equilateral,PiLp.smul_apply,smul_eq_mul]

private theorem scaledEquilateral_coord_one (R : ℝ) (z : Site) :
    scaledEquilateral R z 1 = R⁻¹*(Real.sqrt 3*(z.2:ℝ)/2) := by
  simp [scaledEquilateral,equilateral,PiLp.smul_apply,smul_eq_mul]

private theorem equilateral_norm_sq_coords (u : PhysicalPlane) :
    ‖u‖^2 = (u 0)^2+(u 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]

theorem exists_equilateral_center_near (u : PhysicalPlane) {R : ℝ} (hR : 0 < R) :
    ∃ z : Site, dist u (scaledEquilateral R z) ≤ (2/3 : ℝ) * R⁻¹ := by
  let c := Real.sqrt 3
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc2 : c^2 = 3 := Real.sq_sqrt (by norm_num)
  let v := 2*R*(u 1)/c
  let b := round v
  let w := R*(u 0)-(b:ℝ)/2
  let a := round w
  let z : Site := (a,b)
  have hb : |v-(b:ℝ)| ≤ 1/2 := abs_sub_round v
  have ha : |w-(a:ℝ)| ≤ 1/2 := abs_sub_round w
  have ha2 : (w-(a:ℝ))^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr ha
  have hb2 : (v-(b:ℝ))^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hb
  have h0 : R*((u-scaledEquilateral R z) 0) = w-(a:ℝ) := by
    change R*(u 0-scaledEquilateral R z 0) = _
    rw [scaledEquilateral_coord_zero]
    dsimp [w,z]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    ring
  have h1 : R*((u-scaledEquilateral R z) 1) = c/2*(v-(b:ℝ)) := by
    change R*(u 1-scaledEquilateral R z 1) = _
    rw [scaledEquilateral_coord_one]
    dsimp only [z,Prod.snd]
    change R*(u 1-R⁻¹*(c*(b:ℝ)/2)) = _
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    dsimp only [v]
    field_simp [hc.ne']
  have he : (R*dist u (scaledEquilateral R z))^2 = (w-(a:ℝ))^2+3/4*(v-(b:ℝ))^2 := by
    rw [dist_eq_norm,mul_pow,equilateral_norm_sq_coords,mul_add,← mul_pow,← mul_pow,h0,h1,mul_pow,div_pow,hc2]
    norm_num
  have hNear : R*dist u (scaledEquilateral R z) ≤ 2/3 := by
    refine (sq_le_sq₀ (mul_nonneg hR.le dist_nonneg) (by norm_num)).mp ?_
    rw [he]
    linarith only [ha2,hb2]
  refine ⟨z,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ hR,mul_comm]
  exact hNear

#print axioms exists_equilateral_center_near
end KiwiLean.R404.Triangular.FiniteHexChart
end
