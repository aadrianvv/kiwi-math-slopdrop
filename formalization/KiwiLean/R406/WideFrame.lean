import KiwiLean.R406.WideTilt

/-! A harmonic quadratic dominates the predicted profile on both long sides and the rough growth bound on both short sides. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


def roof (A B D x y : ℝ) := A + B*x + D*(x^2-y^2)

structure Frame (ρ C K : ℝ) where
  B : ℝ
  D : ℝ
  b : ℝ
  ε : ℝ
  bp : 0 < b
  bl : b < 1/2
  ep : 0 < ε
  el : ε ≤ 1
  side : ∀ x y, |x| = 1 → |y| ≤ b → 2*K + ε ≤ roof (C*cos (ρ*π)) B D x y
  lid : ∀ x, |x| ≤ 1 → C*exp (ρ*x)*cos (ρ*(π-b)) + 2*ε ≤ roof (C*cos (ρ*π)) B D x b

theorem frame {ρ C K : ℝ} (lo : 1 < ρ) (hi : ρ ≤ 3/2) (cp : 0 < C) (kp : 0 < K) :
    Nonempty (Frame ρ C K) := by
  let A := C*cos (ρ*π)
  let B := A*ρ
  let D := 2*(2*K+1+|A|+|B|)
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨b,bp,bl,d⟩ := drop lo hi cp D
  let t := cos (ρ*π) - cos (ρ*(π-b))
  have tp : 0 < t := pos_of_mul_pos_right
    (lt_trans (by positivity : 0 < D*b^2) d) (by positivity)
  let ε := min 1 ((C*exp (-ρ)*t-D*b^2)/2)
  have ep : 0 < ε := lt_min zero_lt_one (half_pos (sub_pos.mpr d))
  have el : ε ≤ 1 := min_le_left _ _
  refine ⟨⟨B,D,b,ε,bp,bl,ep,el,?_,?_⟩⟩
  · intro x y hx hy
    have X : x^2 = 1 := by rw [←sq_abs,hx,one_pow]
    have Y : y^2 ≤ 1/2 := by rw [←sq_abs]; nlinarith [abs_nonneg y]
    have V := mul_le_mul_of_nonneg_left (show 1/2 ≤ x^2-y^2 by linarith) dp.le
    have U := neg_le_abs (B*x)
    rw [abs_mul,hx,mul_one] at U
    change 2*K + ε ≤ A + B*x + D*(x^2-y^2)
    have E : D/2 = 2*K+1+|A|+|B| := by unfold D;ring
    linarith [neg_le_abs A]
  intro x hx
  have le : -ρ ≤ ρ*x := by nlinarith [(abs_le.mp hx).1]
  have v := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) cp.le) tp.le
  have h : A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos cp.le (tilt lo hi).1
  have q := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (ρ*x)) h
  have m : ε ≤ (C*exp (-ρ)*t-D*b^2)/2 := min_le_right _ _
  unfold roof B A
  unfold A at q
  unfold t at v m
  linarith [mul_nonneg dp.le (sq_nonneg x)]

end Wide
end KiwiLean.R406
