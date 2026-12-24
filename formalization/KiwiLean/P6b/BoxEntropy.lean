import Mathlib

/-! Quantitative box-entropy gap for P6b §1. Two tangent bounds for
logarithm give a uniform quadratic loss, including thresholds tending
to zero. No compactness argument or boundary regularity is needed. -/
namespace KiwiLean.P6b.Box
open Finset Real
noncomputable section

/-- Subdivide the logarithm at the midpoint. The two tangent errors
already give a quadratic deficit for the single tangent bound. -/
theorem midpoint_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 2) (hb' : b ≤ 2) :
    a * log b ≤ a * log a + (b - a) - (b-a)^2/8 := by
  let d := (a+b)/2
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 2 := by unfold d; linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hb hd)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hd ha)
  rw [Real.log_div hb.ne' hd.ne'] at h₁
  rw [Real.log_div hd.ne' ha.ne'] at h₂
  have h : a * (log b - log a) ≤ b - a - (b-a)^2/8 := by
    calc
      _ ≤ a * ((b/d-1)+(d/a-1)) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = b - a - (b-a)^2/(4*d) := by
        field_simp
        dsimp only [d]
        ring
      _ ≤ _ := sub_le_sub_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)) _
  linarith

variable {I : Type} [Fintype I] {v z : I → ℝ} {τ : ℝ}

private theorem cap_two (hz : ∀ i, 0 < z i) (hs : ∑ i, z i ≤ 1 + τ)
    (ht : τ ≤ 1/2) (i : I) : z i ≤ 2 := by
  have h := (single_le_sum (f := z) (fun j _ ↦ (hz j).le) (mem_univ i)).trans hs
  linarith

/-- Unweighted box logarithm at the reference proportions. -/
theorem log_gap (hv : ∀ i, 0 < v i) (hv₁ : ∑ i, v i = 1)
    (hz : ∀ i, 0 < z i) (hz₁ : ∑ i, z i ≤ 1 + τ) (ht : τ ≤ 1/2) :
    (∑ i, v i * log (z i)) ≤
      (∑ i, v i * log (v i)) + τ - (∑ i, (z i - v i)^2)/8 := by
  have hv₂ (i : I) : v i ≤ 2 := by
    have h := single_le_sum (f := v) (fun j _ ↦ (hv j).le) (mem_univ i)
    linarith
  have h := sum_le_sum (s := univ) (fun i _ ↦
    midpoint_log (hv i) (hz i) (hv₂ i) (cap_two hz hz₁ ht i))
  simp only [sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,← sum_mul,hv₁] at h
  linarith

/-- A record may remove a fraction τ from each part. Bound its actual
product of side lengths, not merely a formal expression involving logs.
The full quadratic penalty is retained in the presence of rounding. -/
theorem volume {n : ℕ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (hv₁ : ∑ i, v i = 1)
    (hz : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i ≤ 1 + τ) (ht : τ ≤ 1/2)
    {m : I → ℕ} (hm : ∀ i, (n:ℝ) * (1-τ) * v i ≤ m i) (hm₁ : ∑ i, m i ≤ n) :
    (∏ i, z i ^ m i) ≤ Real.exp ((n:ℝ) *
      ((∑ i, v i * log (v i)) + τ * (2 - ∑ i, v i * log (v i)) -
        (∑ i, (z i - v i)^2)/16)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 < 1-τ := by linarith
  by_cases hp : ∀ i, 0 < z i
  · have hpos (i : I) : 0 < z i ^ m i := pow_pos (hp i) _
    apply (Real.log_le_iff_le_exp (prod_pos (fun i _ ↦ hpos i))).mp
    rw [Real.log_prod (fun i _ ↦ (hpos i).ne')]
    simp_rw [Real.log_pow]
    let a := (n:ℝ) * (1-τ)
    have hrem (i : I) : (m i : ℝ) * log (z i) ≤ a * (v i * log (z i)) +
        ((m i : ℝ) - a * v i) := by
      have hlog : log (z i) ≤ 1 := (Real.log_le_sub_one_of_pos (hp i)).trans
        (by linarith [cap_two hp hz₁ ht i])
      have h := mul_le_of_le_one_right (sub_nonneg.mpr (hm i)) hlog
      dsimp only [a]
      linarith only [h]
    have hsum := sum_le_sum (s := univ) (fun i _ ↦ hrem i)
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hv₁] at hsum
    have hm' : (∑ i, (m i : ℝ)) ≤ n := by exact_mod_cast hm₁
    have hgap := log_gap hv hv₁ hp hz₁ ht
    have hsq : 0 ≤ ∑ i, (z i - v i)^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    refine hsum.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hgap (show 0 ≤ a from (mul_pos hn' ht').le))
      (sub_le_sub_right hm' (a*1))).trans ?_)
    dsimp only [a]
    have h₁ := mul_nonneg hn'.le (sq_nonneg τ)
    have h₂ := mul_nonneg hn'.le (mul_nonneg (show 0 ≤ 1 - 2*τ by linarith) hsq)
    linarith only [h₁,h₂]
  · push Not at hp
    obtain ⟨i,hi⟩ := hp
    have hmpos : 0 < (m i : ℝ) := lt_of_lt_of_le (mul_pos (mul_pos hn' ht') (hv i)) (hm i)
    have hne : m i ≠ 0 := by exact_mod_cast hmpos.ne'
    rw [prod_eq_zero (mem_univ i) (by rw [le_antisymm hi (hz i),zero_pow hne])]
    exact (Real.exp_pos _).le

#print axioms midpoint_log
#print axioms log_gap
#print axioms volume
end
end KiwiLean.P6b.Box
