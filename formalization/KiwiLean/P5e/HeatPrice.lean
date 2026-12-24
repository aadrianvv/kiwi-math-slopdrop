import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A bounded discrete resolvent for the planar heat kernel. The last
term of the telescoping sum is paid for by a constant one. All time
parameters are real, and the radius parameter a is the squared radius. -/
namespace KiwiLean.P5e
open Real Finset
noncomputable section

def heat (t s : ℝ) := exp (-s/(2*t))/t
def decay (h : ℝ) := (1+h)⁻¹
def timeAt (a h : ℝ) (i : ℕ) := a + i*h
def price (N : ℕ) (a h s : ℝ) :=
  1 + h * ∑ i ∈ range N, decay h ^ i * heat (timeAt a h i) s

variable {a h t s u : ℝ} {N : ℕ}

theorem decay_pos (hh : 0 < h) : 0 < decay h := by unfold decay; positivity
theorem decay_le (hh : 0 < h) : decay h ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1+h)

theorem charge (hh : 0 < h) : decay h + h * decay h = 1 := by
  unfold decay
  field_simp

theorem decay_min {i : ℕ} (hh : 0 < h) (ht : (i:ℝ)*h ≤ 1) :
    exp (-1) ≤ decay h ^ i := by
  rw [exp_neg,decay,inv_pow]
  rw [← one_div,← one_div ((1+h)^i)]
  apply one_div_le_one_div_of_le (by positivity)
  refine (pow_le_pow_left₀ (by positivity)
    (show 1+h ≤ exp h by linarith [add_one_le_exp h]) i).trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr ht

theorem time_pos (ha : 0 < a) (hh : 0 < h) (i : ℕ) : 0 < timeAt a h i := by
  unfold timeAt
  positivity

theorem heat_pos (ht : 0 < t) (s : ℝ) : 0 < heat t s := by unfold heat; positivity

theorem heat_upper (ht : 0 < t) (hs : 0 ≤ s) : heat t s ≤ 1/t := by
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by positivity))) ht.le

theorem heat_mono (ht : 0 < t) (he : s ≤ u) : heat t u ≤ heat t s :=
  div_le_div_of_nonneg_right (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg he) (by positivity))) ht.le

theorem price_pos (ha : 0 < a) (hh : 0 < h) (N : ℕ) (s : ℝ) : 0 < price N a h s := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hh.le (sum_nonneg fun i _ ↦ ?_))
  exact mul_nonneg (pow_nonneg (decay_pos hh).le i) (heat_pos (time_pos ha hh i) s).le

theorem price_mono (ha : 0 < a) (hh : 0 < h) (N : ℕ) (he : s ≤ u) :
    price N a h u ≤ price N a h s := by
  unfold price
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) hh.le)
  exact mul_le_mul_of_nonneg_left (heat_mono (time_pos ha hh i) he)
    (pow_nonneg (decay_pos hh).le _)

theorem price_shift (ha : 0 < a) (hh : 0 < h) (hn : (N:ℝ)*h = 1) (hs : 0 ≤ s) :
    decay h * (1 + h * ∑ i ∈ range N,
      decay h ^ i * heat (timeAt a h i + h) s) ≤ price N a h s := by
  let f (i : ℕ) := decay h ^ i * heat (timeAt a h i) s
  have he : (∑ i ∈ range N, f (i+1)) + f 0 = (∑ i ∈ range N, f i) + f N :=
    (sum_range_succ' f N).symm.trans (sum_range_succ f N)
  have hc : f N ≤ decay h := by
    have hn' : 0 < N := Nat.pos_of_ne_zero (fun he' ↦ by simp [he'] at hn)
    have hc' : decay h ^ N ≤ decay h :=
      (pow_le_pow_of_le_one (decay_pos hh).le (decay_le hh) hn').trans_eq (pow_one _)
    have hu := heat_upper (time_pos ha hh N) hs
    have hl : 1 ≤ timeAt a h N := by unfold timeAt; rw [hn]; linarith
    exact (mul_le_of_le_one_right (pow_nonneg (decay_pos hh).le _)
      (hu.trans (div_le_one_of_le₀ hl (time_pos ha hh N).le))).trans hc'
  have hf : 0 ≤ f 0 :=
    mul_nonneg (pow_nonneg (decay_pos hh).le _) (heat_pos (time_pos ha hh _) _).le
  have hm : decay h * (∑ i ∈ range N, decay h ^ i * heat (timeAt a h i + h) s) =
      ∑ i ∈ range N, f (i+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have ht : timeAt a h (i+1) = timeAt a h i+h := by simp [timeAt]; ring
    simp only [f,pow_succ',ht,mul_assoc]
  change _ ≤ 1+h*(∑ i ∈ range N, f i)
  rw [mul_add,mul_one,mul_left_comm (decay h) h,hm]
  linarith only [charge hh,mul_le_mul_of_nonneg_left hc hh.le,
    mul_nonneg hh.le hf,congrArg (fun x : ℝ ↦ h*x) he]

#print axioms price_shift
end
end KiwiLean.P5e