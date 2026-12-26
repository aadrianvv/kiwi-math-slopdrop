import KiwiLean.S0009.FeeBounds
import KiwiLean.S0009.PeakCharge

/-! Parameters on the entire moderate-deviation range. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

lemma realize_speed {t : ℝ} (p : 0 < t) (u : t < 1) : ∃ V : Tilt, V.speed = t := by
  let r := √((1-t)/(1+t))
  have E : 0 < (1-t)/(1+t) := div_pos (by linarith) (by linarith)
  have D : r^2 = (1-t)/(1+t) := sq_sqrt E.le
  have P : 0 < r := sqrt_pos.mpr E
  have Q : r < 1 := by
    have B : (1-t)/(1+t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  refine ⟨⟨r,P,Q⟩,?_⟩
  change (1-r^2)/(1+r^2) = t
  rw [div_eq_iff (by positivity)]
  linarith [(eq_div_iff (by linarith : 0 < 1+t).ne').mp D]

lemma cubic_exp {y : ℝ} (p : 65536 ≤ y) : y^3 ≤ exp (y/4) := by
  have Y : 0 < y := by linarith
  calc
    _ ≤ (y/16)^4 := by linarith [mul_le_mul_of_nonneg_right p (pow_pos Y 3).le]
    _ ≤ exp (y/16)^4 := pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (y/16)]) _
    _ = _ := by rw [←Real.exp_nat_mul];congr 1;push_cast;ring

lemma moderate {n : ℕ} {y : ℝ} (p : 65536 ≤ y) (l : y ≤ 2*log n) :
    ∃ V : Tilt, V.speed*√n = y ∧ V.speed*y^2 ≤ 1 ∧ V.speed ≤ 1/2 := by
  have N : 0 < n := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.cast_zero,log_zero] at l;linarith)
  have S : 0 < √n := by positivity
  have Y : 0 < y := by linarith
  have H : y^3 ≤ √n := by
    apply (cubic_exp p).trans
    apply le_of_sq_le_sq _ S.le
    rw [sq_sqrt (by positivity),←exp_nat_mul]
    exact (exp_le_exp.mpr (by push_cast;linarith : ↑(2:ℕ)*(y/4) ≤ log n)).trans_eq
      (exp_log (by positivity))
  have D : y/√n ≤ 1/2 := by
    rw [div_le_iff₀ S]
    linarith [mul_le_mul_of_nonneg_right (show 2 ≤ y^2 by nlinarith) Y.le]
  obtain ⟨V,e⟩ := realize_speed (div_pos Y S) (by linarith : y/√n < 1)
  exact ⟨V,by rw [e,div_mul_cancel₀ _ S.ne'],by rw [e,div_mul_eq_mul_div,div_le_one S];linarith,
    by rwa [e]⟩

lemma high_charge {y : ℝ} (p : 65536 ≤ y) {H : ℝ} (b : H ≤ y^2+4) :
    H*charge ⌈y⌉₊ ≤ 1 := by
  let N := ⌈y⌉₊
  have L : y ≤ N := Nat.le_ceil _
  have Y : 0 < y := by linarith
  have U : (N:ℝ) < y+1 := Nat.ceil_lt_add_one Y.le
  have G : H ≤ 2*y^2 := by nlinarith
  have D : (N:ℝ)+2 ≤ 2*y := by linarith
  unfold charge
  rw [exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_le_one (exp_pos _)]
  apply le_trans (mul_le_mul G D (by positivity) (by positivity))
  have C : 4 ≤ exp ((N:ℝ)-y/4) := by linarith [add_one_le_exp ((N:ℝ)-y/4)]
  have F := mul_le_mul C (cubic_exp p) (pow_pos Y 3).le (exp_pos _).le
  rw [←exp_add,sub_add_cancel] at F
  linarith

end Tilt
end KiwiLean.S0009
