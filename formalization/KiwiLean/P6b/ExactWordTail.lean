import Mathlib

/-! Uniform summability of the nonstar word tail after extracting the
four coordinates in two disjoint inversions. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

private theorem shifted_half_summable (r k : ℕ) :
    Summable (fun n : ℕ ↦ ((n:ℝ)+r)^k * (1/2:ℝ)^n) := by
  have H := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
    (r := 1/2) (by norm_num)
  have H' := (summable_nat_add_iff r).mpr H
  have H'' := H'.mul_left ((2:ℝ)^r)
  refine H''.congr fun n ↦ ?_
  push_cast
  rw [pow_add]
  have hx : (2:ℝ)^r*(1/2:ℝ)^r = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((2:ℝ)^r*(1/2:ℝ)^r)*(((n:ℝ)+r)^k*(1/2:ℝ)^n) := by ring
    _ = _ := by rw [hx,one_mul]

theorem uniform_polynomial_word_tail (r k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) {q : ℝ}, 0 ≤ q → q ≤ 1/2 →
      ∑ n ∈ range m, ((n:ℝ)+r)^k*q^n ≤ C := by
  let f (n : ℕ) := ((n:ℝ)+r)^k*(1/2:ℝ)^n
  have hf : Summable f := shifted_half_summable r k
  refine ⟨∑' n, f n,tsum_nonneg (fun _ ↦ by unfold f; positivity), ?_⟩
  intro m q hq hq'
  calc
    _ ≤ ∑ n ∈ range m, f n := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' _) (by positivity)
    _ ≤ _ := hf.sum_le_tsum _ (fun n _ ↦ by unfold f; positivity)

theorem nonstar_mass_upper (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) {a q : ℝ}, 0 ≤ a → 0 ≤ q → q ≤ 1/2 →
      ∑ w ∈ range m, ((w:ℝ)+5)^(2*k+4)*a*q^w ≤ C*a := by
  obtain ⟨C,hC,h⟩ := uniform_polynomial_word_tail 5 (2*k+4)
  refine ⟨C,hC,fun m a q ha hq hq' ↦ ?_⟩
  calc
    _ = (∑ w ∈ range m, ((w:ℝ)+5)^(2*k+4)*q^w)*a := by rw [sum_mul]; apply sum_congr rfl; intros; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h m hq hq') ha

/-- The nonstar contribution is eventually smaller than the lost
two-edge star contribution whenever a disjoint pair exists. -/
theorem nonstar_strictly_dominated {n s t C M z : ℝ} (hn : 0 < n)
    (hs : 0 < s) (ht : 1 < t) (hsn : s ≤ n) (htn : t ≤ n)
    (hlarge : C < 2*n) (hM : 0 < M)
    (hz : z ≤ C*M/n^4) :
    z < 2*M/(s*t*(t-1)) := by
  have ht' : 0 < t-1 := sub_pos.mpr ht
  have hC' : C*M/n^4 < 2*M/n^3 := by
    calc
      _ < (2*n)*M/n^4 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlarge hM) (by positivity)
      _ = _ := by
        have hne := hn.ne'
        field_simp
  have hd : s*t*(t-1) ≤ n^3 := by
    have H := mul_le_mul hsn htn (by linarith : 0 ≤ t) hn.le
    have Hp := mul_le_mul H (show t-1≤n by linarith) ht'.le (mul_nonneg hn.le hn.le)
    simpa [pow_succ,pow_two] using Hp
  exact (hz.trans_lt hC').trans_le
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)

#print axioms nonstar_strictly_dominated
#print axioms nonstar_mass_upper
end
end KiwiLean.P6b
