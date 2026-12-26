import KiwiLean.S0009.PeakAvoid

/-! Telescoping the geometric prices of the competing maxima.
The cutoff is left as a parameter so that the estimate applies at
the logarithmic thresholds needed for both sides of the test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def charge (j : ℕ) := ((j:ℝ)+2)*exp (-(j:ℝ))
def capacity := 16*blockConstant+exp 1
def chargeRate := avoidRate*exp (-128)
def account (H : ℝ) (j : ℕ) := exp (-(chargeRate*H*charge j))

lemma charge_pos (j : ℕ) : 0 < charge j := by unfold charge;positivity
lemma capacity_pos : 0 < capacity := by
  have := blockConstant_pos
  unfold capacity
  positivity
lemma chargeRate_pos : 0 < chargeRate := mul_pos avoidRate_pos (exp_pos _)

lemma charge_decrease (j : ℕ) : charge (j+1) ≤ 3/4*charge j := by
  unfold charge
  rw [Nat.cast_add,Nat.cast_one,neg_add,exp_add]
  have F := mul_le_mul_of_nonneg_left exp_inv_le
    (show 0 ≤ ((j:ℝ)+1+2)*exp (-(j:ℝ)) by positivity)
  linarith [show 0 ≤ j*exp (-(j:ℝ)) by positivity]

lemma account_drop {H : ℝ} (p : 0 < H) (j : ℕ) :
    account H j * charge j ≤ (account H (j+1)-account H j)*(4/chargeRate)/H := by
  have E := chargeRate_pos
  let d := chargeRate*H*(charge j-charge (j+1))
  have L : account H (j+1) = account H j * exp d := by
    unfold account d
    rw [←exp_add]
    congr 1;ring
  have B : chargeRate*H*charge j/4 ≤ d := by
    unfold d
    linarith [mul_le_mul_of_nonneg_left (charge_decrease j)
      (show 0 ≤ chargeRate*H by positivity)]
  have C : 0 < account H j := exp_pos _
  rw [L]
  field_simp
  linarith [add_one_le_exp d]

lemma killed_charge (V : Tilt) (j : ℕ) :
    V.experiment.real (V.Peak j) ≤ capacity*charge j := by
  have P := blockConstant_pos
  rcases le_or_gt 2 (j:ℝ) with q|q
  · apply (V.killed_peak q).trans
    unfold capacity charge
    rw [mul_assoc (16*blockConstant)]
    gcongr <;> linarith [exp_pos 1]
  have A : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 from Nat.le_of_lt_succ (by exact_mod_cast q))
  have C : V.experiment.real (V.Peak j) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans (probReal_univ (μ := V.experiment)).le
  apply C.trans
  rw [charge,←mul_assoc]
  have H : 1 ≤ exp 1*exp (-(j:ℝ)) := by rw [←exp_add];exact one_le_exp (by linarith)
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (le_add_of_nonneg_left (show 0 ≤ 16*blockConstant by positivity)).trans
    (le_mul_of_one_le_right capacity_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))

lemma avoid_charge (V : Tilt) {h : ℕ} (j : ℕ) (g : 4*(j+128:ℝ) ≤ h*V.speed)
    (q : V.speed*(j+128:ℝ) ≤ 1/8) :
    (V.through h).real (V.Peak (j+128))ᶜ ≤ account (h*V.speed) j := by
  apply (V.avoid_bound (by linarith [Nat.cast_nonneg (α := ℝ) j]) q g).trans
  unfold account chargeRate charge
  rw [exp_le_exp,neg_le_neg_iff,neg_add,exp_add]
  have C := avoidRate_pos
  have S := V.speed_pos
  linarith [show 0 ≤ avoidRate*h*V.speed*exp (-(j:ℝ))*exp (-128) by positivity]

end Tilt
end KiwiLean.S0009
