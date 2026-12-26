import KiwiLean.S0009.Smooth
import KiwiLean.S0009.AtomLower
import KiwiLean.S0009.WindowLower

/-! Matching lower density on the central parity class with
a short killed continuation removed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma solid_center {n h k : ℕ} {x y : ℝ} (p : 512 ≤ y) (small : 2*x ≤ y)
    (heat : V.speed*√n = y) (lb : y^2+3 ≤ h*V.speed) (ub : h*V.speed ≤ y^2+4)
    (le : k ≤ n) (d : ((n:ℝ)-k)*V.speed^2 ≤ 4*x) :
    128 ≤ √k ∧ |(h:ℝ)-k*V.speed| ≤ 8*√k ∧ V.speed ≤ h/(k:ℝ) := by
  have E := V.speed_pos
  have U := V.speed_lt
  have H : n*V.speed^2 = y^2 := by rw [←heat,mul_pow,sq_sqrt (by positivity),mul_comm]
  have F : k*V.speed^2 ≤ y^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (sq_nonneg _)).trans H.le
  have T : y/2 ≤ √k*V.speed := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith
  have K : 128 ≤ √k := by nlinarith [sqrt_nonneg (k:ℝ)]
  have B : (k:ℝ)*V.speed ≤ h := by
    apply le_of_mul_le_mul_right _ E
    linarith
  refine ⟨K,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr B)]
    apply le_of_mul_le_mul_right _ E
    linarith
  have M : 0 < (k:ℝ) := sqrt_pos.mp (by linarith)
  rw [le_div_iff₀ M,mul_comm]
  exact B

theorem solid {n h : ℕ} {x y : ℝ} (p : 512 ≤ y) (small : 2*x ≤ y) (q : V.speed ≤ 1/2)
    (heat : V.speed*√n = y) (lb : y^2+3 ≤ h*V.speed) (ub : h*V.speed ≤ y^2+4) :
    V.Solid n h x (atomConstant*V.speed^2/y) := by
  intro k le e d
  obtain ⟨K,C,B⟩ := V.solid_center p small heat lb ub le d
  have P : 0 < (k:ℝ) := sqrt_pos.mp (by linarith)
  have D := V.atom_lower K q (z := h) (by rwa [Int.cast_natCast]) (by omega)
  rw [V.through_atom (by exact_mod_cast P)]
  have S := V.speed_pos
  have T := atomConstant_pos
  apply le_trans _ (mul_le_mul B D (by positivity) (by positivity))
  have Y : 0 < y := by linarith
  have H : √k*V.speed ≤ y :=
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr le)) S.le).trans
      (by rw [mul_comm,heat])
  field_simp
  linarith

end Tilt
end KiwiLean.S0009
