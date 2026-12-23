import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct scalar recursion for the probability of at least one reachable
marker. It gives the first-order lower bound without a global second
moment on the tree or a random choice of a candidate stem. -/
namespace KiwiLean.S0012
open scoped BigOperators

theorem bernoulli_union_bounds {r : ℝ} (hr : 0≤r) (hr' : r≤1) (k : ℕ) :
    (k:ℝ)*r - (k:ℝ)*((k:ℝ)-1)*r^2/2 ≤ 1-(1-r)^k ∧
    1-(1-r)^k ≤ (k:ℝ)*r := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    simp only [Nat.cast_succ,pow_succ (1-r) k]
    have hu := mul_le_mul_of_nonneg_left ih.2 hr
    have hq : (1-r)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hnn := mul_nonneg hr (sub_nonneg.mpr hq)
    exact ⟨by nlinarith [ih.1],by nlinarith [ih.2]⟩

theorem bernoulli_capped_lower {r B : ℝ} (hr : 0≤r) (hr' : r≤1) {k : ℕ} (hk : (k:ℝ)≤B) :
    (k:ℝ)*r*(1-B*r) ≤ 1-(1-r)^k := by
  apply le_trans _ (bernoulli_union_bounds hr hr' k).1
  have Bp : 0≤B := (Nat.cast_nonneg k).trans hk
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg r)) (show 0≤2*B-(k:ℝ)+1 by linarith)]

theorem marker_survival_lower {p a B : ℝ} (_hp : 0≤p) (ha : 0≤a) (hB : 0≤B)
    (z : ℕ→ℝ) (hz0 : z 0=p) (hnn : ∀ n, 0≤z n)
    (hup : ∀ n,z (n+1)≤a*z n) (hlo : ∀ n, a*z n*(1-B*z n)≤z (n+1)) :
    ∀ n, p*a^n*(1-B*p*∑ i∈Finset.range n,a^i)≤z n ∧ z n≤p*a^n := by
  intro n
  induction n with
  | zero => simp [hz0]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih.1 ha
    have h2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hnn n,mul_nonneg _hp (pow_nonneg ha n)]) ih.2) (mul_nonneg ha hB)
    constructor
    · apply le_trans _ (hlo n)
      rw [pow_succ,Finset.sum_range_succ]
      nlinarith [h1,h2]
    · apply (hup n).trans
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left ih.2 ha

#print axioms marker_survival_lower
end KiwiLean.S0012
