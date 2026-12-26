import KiwiLean.S0009.Ballot
import KiwiLean.S0009.Bias

/-! Local comparison of neighbouring atoms of the endpoint law.
The estimate is one-sided and remains valid arbitrarily far from
the mean as long as each step heads towards the centre. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Coin

structure Regular (P : Coin) (θ : ℝ) : Prop where
  total : P.up+P.down = 1
  diff : P.up-P.down = θ
  bound : |θ| ≤ 3/4

lemma endpoint_nn (P : Coin) (n : ℕ) (z : ℤ) : 0 ≤ P.endpoint n z := measureReal_nonneg

lemma adjacent (P : Coin) {n : ℕ} (p : 0 < n) (z : ℤ) :
    P.down*((n:ℝ)+z)*P.endpoint n z = P.up*(n-(z:ℝ)+2)*P.endpoint n (z-2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have A := P.balance k z
  have B := P.balance k (z-2)
  have C := P.endpoint_step k (z-2)
  rw [show z-2+1=z-1 by omega] at C
  push_cast at B ⊢
  linarith [congrArg (fun x => P.down*x) A,congrArg (fun x => P.up*x) B,
    congrArg (fun x => 2*(k+1:ℝ)*P.up*x) C]

lemma jump_factor {n D U x y : ℝ} (p : 128 ≤ √n) (lo : n/64 ≤ D) (gap : U-D ≤ 12*√n)
    (yn : 0 ≤ y) (eq : D*x = U*y) :
    x ≤ exp (768/√n)*y := by
  have sp : 0 < √n := by linarith
  have np := Real.sqrt_pos.mp sp
  have B := mul_le_mul_of_nonneg_right lo (show 0 ≤ 768/√n by positivity)
  have C : n/64*(768/√n) = 12*√n := by field_simp;rw [sq_sqrt np.le];ring
  have E : U ≤ D*exp (768/√n) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (768/√n)) (by linarith : 0 ≤ D)]
  apply le_of_mul_le_mul_left _ (show 0 < D by linarith)
  rw [eq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right E yn

namespace Regular
variable {P : Coin} {θ : ℝ} (R : P.Regular θ)
include R

lemma backward {n : ℕ} (p : 128 ≤ √n) {z : ℤ} (h : n*θ-10*√n ≤ (z:ℝ)) :
    P.endpoint n z ≤ exp (768/√n)*P.endpoint n (z-2) := by
  have S := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have L : 128*√n ≤ (n:ℝ) := by nlinarith
  have N : 0 < (n:ℝ) := by nlinarith
  obtain ⟨a,b⟩ := abs_le.mp R.bound
  apply jump_factor p _ _ (P.endpoint_nn _ _) (P.adjacent (by exact_mod_cast N) z)
  · have H : (n:ℝ)/8 ≤ n+z := by nlinarith
    nlinarith [R.diff,R.total,show 1/8 ≤ P.down by linarith [R.diff,R.total]]
  have B := congrArg (fun x => (n:ℝ)*x) R.total
  have A := congrArg (fun x => (z:ℝ)*x) R.total
  have C := congrArg (fun x => (n:ℝ)*x) R.diff
  linarith [R.total,P.dn]

lemma forward {n : ℕ} (p : 128 ≤ √n) {z : ℤ} (h : (z:ℝ) ≤ n*θ+10*√n) :
    P.endpoint n z ≤ exp (768/√n)*P.endpoint n (z+2) := by
  have S := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have L : 128*√n ≤ (n:ℝ) := by nlinarith
  have N : 0 < (n:ℝ) := by nlinarith
  obtain ⟨a,b⟩ := abs_le.mp R.bound
  have E := (P.adjacent (by exact_mod_cast N : 0 < n) (z+2)).symm
  rw [add_sub_cancel_right] at E
  push_cast at E
  apply jump_factor p _ _ (P.endpoint_nn _ _) E
  · have H : (n:ℝ)/8 ≤ n-z := by nlinarith
    nlinarith [R.diff,R.total,show 1/8 ≤ P.up by linarith [R.diff,R.total]]
  have A := congrArg (fun x => (z:ℝ)*x) R.total
  have C := congrArg (fun x => (n:ℝ)*x) R.diff
  linarith [R.total,P.un]

end Regular
end Coin
end KiwiLean.S0009
