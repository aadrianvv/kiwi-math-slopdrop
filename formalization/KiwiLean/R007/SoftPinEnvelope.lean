import KiwiLean.R007.PinBoxes
import KiwiLean.R007.ShellGeometry
import Mathlib.Algebra.Order.Field.GeomSum
/-! The two physical pin profiles have uniformly summable shell prices, independently of the duration. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Real
def pinDecay := exp (-(1:ℝ)/2)
theorem pin_decay_mem : 0 < pinDecay ∧ pinDecay<1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩
theorem pin_shell_envelope {T x : ℝ} (h : x∈Icc 0 T) :
    boxWall T x ≤ 2*pinDecay^⌊endDepth T x⌋₊ := by
  let j := ⌊endDepth T x⌋₊
  have f : (j:ℝ) ≤ endDepth T x := Nat.floor_le (endDepth_mem h).1
  have l := f.trans (min_le_left x (T-x))
  have r := f.trans (min_le_right x (T-x))
  have Q : pinDecay^j=exp (-(j:ℝ)/2) := by
    rw [pinDecay,←exp_nat_mul];congr 1;ring
  change exp (-x/2)+exp (-(T-x)/2) ≤ 2*pinDecay^j
  rw [Q]
  linarith only [exp_le_exp.mpr (by linarith only [l] : -x/2 ≤ -(j:ℝ)/2),
    exp_le_exp.mpr (by linarith only [r] : -(T-x)/2 ≤ -(j:ℝ)/2)]
theorem pin_envelope_sum (n : ℕ) {e : ℝ} (he : 0≤e) :
    ∑ j ∈ Finset.range n,(2*e)*pinDecay^j ≤ 2*e/(1-pinDecay) := by
  have S : ∑ i ∈ Finset.Ico 0 n, pinDecay^i ≤ pinDecay^(0:ℕ)/(1-pinDecay) :=
    geom_sum_Ico_le_of_lt_one pin_decay_mem.1.le pin_decay_mem.2
  have A : ∑ i ∈ Finset.range n, pinDecay^i ≤ 1/(1-pinDecay) := by simpa using S
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left A (by positivity)).trans_eq (by ring)
#print axioms pin_shell_envelope
#print axioms pin_envelope_sum
end KiwiLean.R007.Gaussian
