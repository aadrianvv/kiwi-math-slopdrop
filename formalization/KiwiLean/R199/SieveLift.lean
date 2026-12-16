import KiwiLean.R199.SieveRecursion

/-!
# R199 §7: extending a local avoidance bound

Instead of counting ordered products, average one unmarked prime at
a time. The second moment of the number of unmarked prime divisors
controls overlaps, so no upper bound for their reciprocal mass is
needed. Each step raises the top of the usable range by a factor 3^k.
-/

namespace KiwiLean.R199.Sieve

open Finset
noncomputable section

private theorem average {P W : Finset ℕ} {X c : ℝ}
    (pr : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ W, p.Prime ∧ p ∉ P)
    (hl : ∀ p ∈ W,
      c*(X/p) ≤ ((survivors P (X/p)).card:ℝ)) :
    c * X * mass W ≤ ∑ n ∈ survivors P X, weight W n := by
  rw [weight_sum,mass,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [multiples_survivors pr (hw p hp).1 (hw p hp).2 X,mul_assoc,← div_eq_mul_inv]
  exact hl p hp

theorem step {P W : Finset ℕ} {X c : ℝ}
    (pr : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ W, p.Prime ∧ p ∉ P)
    (hm : 1/14400 ≤ mass W) (hc : 0 ≤ c) (hx : 0 ≤ X)
    (hl : ∀ p ∈ W, c*(X/p) ≤ ((survivors P (X/p)).card:ℝ)) :
    c^2/14401 * X ≤ ((survivors P X).card:ℝ) := by
  let S := survivors P X
  let M := mass W
  have mp : 0 < M := lt_of_lt_of_le (by norm_num) hm
  have h₁ := average pr hw hl
  have h₂ : ∑ n ∈ S, (weight W n)^2 ≤ X*M^2 + X*M :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (weight_square_upper hx (fun p hp => (hw p hp).1))
  have ineq (n : ℕ) (_hn : n ∈ S) :
      2*c*(M+1)*weight W n ≤ c^2*(weight W n)^2 + (M+1)^2 := by
    linarith [sq_nonneg (c * weight W n - (M+1))]
  have hh := sum_le_sum ineq
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have a : c^2*X*M*(M+1) ≤ (S.card:ℝ)*(M+1)^2 := by
    have low := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*c*(M+1) by positivity)
    have high := mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)
    unfold S M at *
    linarith
  have b : (M+1) ≤ 14401*M := by change 1/14400 ≤ M at hm; linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (M+1)^2 by positivity)
  change _ ≤ (S.card:ℝ)*(M+1)^2
  have hb := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ c^2*X*(M+1) by positivity)
  linarith

def lifted (c : ℝ) : ℕ → ℝ
  | 0 => c
  | l+1 => min (lifted c l) ((lifted c l)^2/14401)

theorem lifted_pos {c : ℝ} (hc : 0 < c) (l : ℕ) : 0 < lifted c l := by
  induction l with
  | zero => exact hc
  | succ l ih => rw [lifted]; positivity

theorem extend {P W : Finset ℕ} {c : ℝ} {k : ℕ} (hc : 0 < c)
    (pr : ∀ p ∈ P, p.Prime) (hm : 1/14400 ≤ mass W)
    (hw : ∀ p ∈ W, p.Prime ∧ p ∉ P ∧ (3:ℝ)^k < p ∧ (p:ℝ) ≤ 3^(2*k))
    (hbase : ∀ X : ℝ, 3^(4*k) ≤ X → X ≤ 3^(8*k) →
      c*X ≤ ((survivors P X).card:ℝ)) (l : ℕ) :
    ∀ X : ℝ, 3^(4*k) ≤ X → X ≤ 3^((8+l)*k) →
      lifted c l * X ≤ ((survivors P X).card:ℝ) := by
  induction l with
  | zero => exact hbase
  | succ l ih =>
    intro X lo hi
    have hx : 0 ≤ X := le_trans (by positivity) lo
    rw [lifted]
    by_cases h : X ≤ 3^((8+l)*k)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans (ih X lo h)
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
    apply step pr (fun p hp => ⟨(hw p hp).1,(hw p hp).2.1⟩) hm (lifted_pos hc l).le hx
    intro p hp
    obtain ⟨_,_,a,b⟩ := hw p hp
    have pos : (0:ℝ) < p := lt_trans (by positivity) a
    apply ih
    · rw [le_div_iff₀ pos]
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← pow_add]
      exact (pow_le_pow_right₀ (by norm_num) (by nlinarith : 4*k+2*k ≤ (8+l)*k)).trans
        (le_of_not_ge h)
    · rw [div_le_iff₀ pos]
      refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a.le (by positivity)))
      rw [← pow_add,show (8+(l+1))*k=(8+l)*k+k by ring]

end
end KiwiLean.R199.Sieve
