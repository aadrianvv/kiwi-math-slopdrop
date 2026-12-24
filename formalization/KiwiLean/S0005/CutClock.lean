import KiwiLean.S0005.CutWatch
import KiwiLean.S0005.CutFrequent

/-! # A sequence of observation times for testing cut points near zero -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter Topology
set_option autoImplicit false

def instant (D : ℝ) (i : ℕ) := exp (-((D+4)*(i+1)))
def diskSize (D : ℝ) (i : ℕ) := D * instant D i

variable {D : ℝ} {i j : ℕ}

theorem instant_pos (D : ℝ) (i : ℕ) : 0 < instant D i := Real.exp_pos _

theorem size_pos (hD : 1 ≤ D) (i : ℕ) : 0 < diskSize D i :=
  mul_pos (zero_lt_one.trans_le hD) (instant_pos D i)

theorem instant_small (hD : 1 ≤ D) (i : ℕ) : 2*instant D i ≤ 1 := by
  unfold instant
  rw [exp_neg,← one_div,← mul_div_assoc,div_le_one (by positivity)]
  have l := Real.add_one_le_exp ((D+4)*(i+1))
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

theorem size_small (hD : 1 ≤ D) (i : ℕ) : diskSize D i ≤ 1 := by
  unfold diskSize instant
  rw [exp_neg,← one_div,← mul_div_assoc,div_le_one (by positivity)]
  have l := Real.add_one_le_exp ((D+4)*(i+1))
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

theorem instant_mem (hD : 1 ≤ D) (i : ℕ) : instant D i ∈ Icc (0:ℝ) 1 :=
  ⟨(instant_pos _ _).le,by linarith [instant_small hD i]⟩

theorem instant_limit (hD : 1 ≤ D) : Tendsto (instant D) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop (by linarith : 0 < D+4)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)))

theorem size_limit (hD : 1 ≤ D) : Tendsto (diskSize D) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (instant_limit hD).const_mul D

theorem instant_half (hD : 1 ≤ D) (ij : i < j) : 2*instant D j ≤ instant D i := by
  have b : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
  have l : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right l (instant_pos D j).le).trans
  unfold instant
  rw [← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ D+4)]

theorem log_cost (hD : 1 ≤ D) (i : ℕ) :
    100 + log (1/diskSize D i) ≤ (D+104)*(i+1) := by
  have p := zero_lt_one.trans_le hD
  rw [one_div,log_inv,diskSize,log_mul p.ne' (instant_pos _ _).ne',instant,log_exp]
  linarith [Real.log_nonneg hD,Nat.cast_nonneg (α:=ℝ) i]

theorem log_gap (hD : 1 ≤ D) (ij : i < j) :
    ((j-i:ℕ):ℝ)+1 ≤ log (instant D i/diskSize D j) - 1 := by
  have p := zero_lt_one.trans_le hD
  have b : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
  rw [log_div (instant_pos _ _).ne' (size_pos hD j).ne',diskSize,
    log_mul p.ne' (instant_pos _ _).ne',instant,instant,log_exp,log_exp,Nat.cast_sub ij.le]
  nlinarith [Real.log_le_sub_one_of_pos p,mul_le_mul_of_nonneg_left b p.le]

theorem log_horizon (hD : 1 ≤ D) (i : ℕ) :
    (i:ℝ)+1 ≤ log (1/diskSize D i) - 1 := by
  have p := zero_lt_one.trans_le hD
  rw [one_div,log_inv,diskSize,log_mul p.ne' (instant_pos _ _).ne',instant,log_exp]
  nlinarith [Real.log_le_sub_one_of_pos p,Nat.cast_nonneg (α:=ℝ) i]

#print axioms log_gap
#print axioms instant_limit
end KiwiLean.S0005.Cut
