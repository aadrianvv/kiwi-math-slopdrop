import KiwiLean.S0009.BiasTail
import KiwiLean.S0009.AtomUpper

/-! A uniform local Gaussian bound, combining the comparison to
a second coin with its maximal atom estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma gaussian_atom {n : ℕ} (p : 128 ≤ √n) (q : V.speed ≤ 1/2) {z : ℕ} (e : z ≤ n) :
    V.drift.endpoint n z ≤ exp (-(((z:ℝ)-n*V.speed)^2/(4*n)))*(exp 768/√n) := by
  let δ := (V.speed+(z:ℝ)/n)/2
  have P : 0 < (n:ℝ) := sqrt_pos.mp (by linarith)
  have D : |δ| ≤ 3/4 := by
    have H := V.speed_pos
    rw [abs_of_pos (by unfold δ;positivity : 0 < δ)]
    unfold δ
    linarith [(div_le_one P).mpr (show (z:ℝ) ≤ n by exact_mod_cast e)]
  have L : |δ| < 1 := by linarith
  have R : (bias δ L).Regular δ :=
    ⟨bias_total _ _,by simp only [bias];ring,D⟩
  have H := V.change_atom (by exact_mod_cast P : 0 < n) (z := z) L
    (by rw [Int.cast_natCast];unfold δ;ring)
  rw [Int.cast_natCast] at H
  exact H.trans (mul_le_mul_of_nonneg_left (R.atom_upper p _) (exp_pos _).le)

lemma atom_decay {A B y : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B)
    (yp : 4 ≤ y) (l : y^2/8 ≤ A*B) :
    y*A*exp (-((A-B)^2/4)) ≤ 4096*B^2 := by
  rcases le_or_gt A (2*B) with E|E
  · have H : y ≤ 4*B := by nlinarith
    apply (mul_le_of_le_one_right (mul_nonneg (by linarith) an)
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (A-B)]))).trans
    nlinarith [mul_le_mul H E an (by linarith : 0 ≤ 4*B)]
  have ap : 0 < A := by linarith
  have K : 1 ≤ A*B := by nlinarith
  have Y : y ≤ 4*A := by nlinarith
  have U : (A-B)^2/4 ≥ A^2/16 := by nlinarith [sq_nonneg (A-2*B)]
  have F : A^4 ≤ 1024*exp ((A-B)^2/4) := by
    have P := add_one_le_exp (A^2/32)
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ A^2/32)
      (show A^2/32 ≤ exp (A^2/32) by linarith) 2
    rw [←Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(A^2/32)=A^2/16 by norm_num;ring] at H
    linarith [exp_le_exp.mpr U]
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ap)
  linarith [mul_le_mul_of_nonneg_right Y (pow_pos ap 3).le,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) K) (exp_pos ((A-B)^2/4)).le]

end Tilt
end KiwiLean.S0009
