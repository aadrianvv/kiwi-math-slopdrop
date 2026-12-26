import KiwiLean.S0003.ZeroLimit
import KiwiLean.S0003.VertexCount
import Mathlib.Data.Nat.Choose.Cast

/-! Poisson mixing and binomial moments, directly from convergent
real series. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

def poisson (u : ℝ) (n : ℕ) := exp (-u) * (u^n/n.factorial)
def blend (u : ℝ) (f : ℕ → ℝ) := ∑' n, poisson u n * f n
def lowerPowers (u : ℝ) (d : ℕ) := ∑ k ∈ Finset.range d, u^k/(k.factorial:ℝ)

lemma poisson_nn {u : ℝ} (p : 0 ≤ u) (n : ℕ) : 0 ≤ poisson u n := by
  unfold poisson
  positivity

lemma poisson_total (u : ℝ) : HasSum (poisson u) 1 := by
  have K := (exponential_series u).mul_left (exp (-u))
  rw [←exp_add,neg_add_cancel,exp_zero] at K
  exact K

lemma poisson_powers (u v : ℝ) :
    HasSum (fun n => poisson u n*v^n) (exp (-u+u*v)) := by
  rw [exp_add]
  apply ((exponential_series (u*v)).mul_left (exp (-u))).congr_fun
  intro n
  unfold poisson
  rw [mul_pow]
  ring

lemma poisson_choose (u : ℝ) (k : ℕ) :
    HasSum (fun n => poisson u n*(n.choose k:ℝ)) (u^k/k.factorial) := by
  rw [←hasSum_nat_add_iff' k,Finset.sum_eq_zero (fun n h => by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp h),Nat.cast_zero,mul_zero]),sub_zero]
  have H := (poisson_total u).mul_right (u^k/k.factorial)
  rw [one_mul] at H
  apply H.congr_fun
  intro n
  unfold poisson
  rw [Nat.add_comm n k,Nat.cast_add_choose ℝ,pow_add]
  field_simp

lemma poisson_initial (u : ℝ) (d : ℕ) :
    HasSum (fun n => poisson u n*initial d n) (lowerPowers u d) := by
  induction d with
  | zero => simp [initial,lowerPowers,hasSum_zero]
  | succ d ih =>
    simp only [initial,lowerPowers,Finset.sum_range_succ,mul_add]
    exact ih.add (poisson_choose u d)

lemma poisson_bound {u : ℝ} (p : 0 ≤ u) {f : ℕ → ℝ}
    (b : ∀ n : ℕ, |f n| ≤ 2^n) :
    Summable (fun n => poisson u n*f n) := by
  apply Summable.of_norm_bounded (poisson_powers u 2).summable
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (poisson_nn p n)]
  exact mul_le_mul_of_nonneg_left (b n) (poisson_nn p n)

theorem blend_bounds {u : ℝ} (p : 0 ≤ u) {f : ℕ → ℝ} (d : ℕ) (v : ℝ)
    (b : ∀ n : ℕ, |f n| ≤ 2^n)
    (h : ∀ n, (n.choose d:ℝ)*v ≤ f n ∧ f n ≤ initial d n+(n.choose d:ℝ)*v) :
    u^d/d.factorial*v ≤ blend u f ∧ blend u f ≤ lowerPowers u d+u^d/d.factorial*v := by
  have K := poisson_bound p b
  have V := (poisson_choose u d).mul_right v
  have H := (poisson_initial u d).add V
  constructor
  · rw [←V.tsum_eq]
    apply V.summable.tsum_le_tsum _ K
    intro n
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n).1 (poisson_nn p n)
  rw [←H.tsum_eq]
  apply K.tsum_le_tsum _ H.summable
  intro n
  rw [mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (h n).2 (poisson_nn p n)

end Arrangement
end KiwiLean.S0003
