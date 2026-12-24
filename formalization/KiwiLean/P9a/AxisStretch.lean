import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Stretching just one axis. The other directions are fixed. -/
namespace KiwiLean.P9a.Geometry
open Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : E} {a : ℝ}

def stretch (n : E) (a : ℝ) : E →ₗ[ℝ] E :=
  1 + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ((a-1) • n)).comp (innerₗ E n)

theorem stretch_apply (n : E) (a : ℝ) (x : E) :
    stretch n a x = x + (⟪n,x⟫ * (a-1)) • n := by
  simp only [stretch, LinearMap.add_apply, Module.End.one_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply, innerₗ_apply_apply, smul_smul]

theorem stretch_inner (n : E) (a : ℝ) (x y : E) :
    ⟪stretch n a x,y⟫ = ⟪x,stretch n a y⟫ := by
  rw [stretch_apply, stretch_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x n]
  ring

theorem inner_stretch (hn : ‖n‖ = 1) (a : ℝ) (x : E) :
    ⟪n, stretch n a x⟫ = a * ⟪n,x⟫ := by
  rw [stretch_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem stretch_mul (hn : ‖n‖ = 1) (a b : ℝ) (x : E) :
    stretch n a (stretch n b x) = stretch n (a*b) x := by
  rw [stretch_apply, inner_stretch hn, stretch_apply, stretch_apply, add_assoc, ← add_smul]
  congr 2
  ring

theorem stretch_inv (hn : ‖n‖ = 1) (ha : a ≠ 0) (x : E) :
    stretch n a (stretch n a⁻¹ x) = x := by
  rw [stretch_mul hn, mul_inv_cancel₀ ha, stretch_apply]
  simp

def axisEquiv (hn : ‖n‖ = 1) (ha : a ≠ 0) : E ≃ₗ[ℝ] E :=
  { stretch n a with
    invFun := stretch n a⁻¹
    left_inv := fun x ↦ by
      change stretch n a⁻¹ (stretch n a x) = x
      rw [stretch_mul hn, inv_mul_cancel₀ ha, stretch_apply]
      simp
    right_inv := stretch_inv hn ha }

theorem stretch_sq (hn : ‖n‖ = 1) (a : ℝ) (x : E) :
    ‖stretch n a x‖ ^ 2 = ‖x‖^2 + (a^2-1) * ⟪n,x⟫^2 := by
  rw [stretch_apply, norm_add_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm x n]
  ring

theorem stretch_large (hn : ‖n‖ = 1) (ha : 1 ≤ a) (x : E) :
    ‖x‖ ≤ ‖stretch n a x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), stretch_sq hn]
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem stretch_bound (hn : ‖n‖ = 1) {b : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ b) (x : E) :
    ‖stretch n a x‖ ≤ b * ‖x‖ := by
  have hh : ⟪n,x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [hn, one_mul, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm n x) 2
  have hab : a ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), stretch_sq hn, mul_pow]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg ⟪n,x⟫),
    mul_nonneg (show 0 ≤ b^2-1 by nlinarith) (sub_nonneg.mpr hh)]

theorem stretch_double (hn : ‖n‖ = 1) (a : ℝ) (x : E) :
    ‖stretch n (2*a) x‖ ≤ 2 * ‖stretch n a x‖ := by
  rw [← stretch_mul hn]
  exact stretch_bound hn (by norm_num) (by norm_num) _

#print axioms stretch_bound
#print axioms stretch_double
end
end KiwiLean.P9a.Geometry
