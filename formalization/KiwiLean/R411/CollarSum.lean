import KiwiLean.R411.CollarCapped

/-! # Summing the logarithmic derivative on the capped grid -/
noncomputable section
namespace KiwiLean.R411.Collar
open Finset

def start (n k : ℕ) := 0.08*((k:ℝ)/n)^2

def barrier (n : ℕ) (u b : ℝ) :=
  ∑ i ∈ range n, 1/(u+min b (grid ((i:ℝ)/n)))

variable {n k : ℕ}

private theorem squares (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ)^2 ≤ (n:ℝ)^3/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [show 0 ≤ (n:ℝ) by positivity]

private theorem correction (hn : 0 < n) :
    0.49*(n:ℝ) ≤ ∑ i ∈ range n, (0.8625-1.1*((i:ℝ)/n)^2) := by
  simp_rw [div_pow]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,←sum_div]
  have hh : (∑ i ∈ range n, (i:ℝ)^2)/(n:ℝ)^2 ≤ n/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [squares n]
  linarith [show 0 ≤ (n:ℝ) by positivity]

theorem barrier_sum (hk : 0 < k) (hkn : k < n) :
    barrier n (start n k) (width n k) ≤
      (n:ℝ)^2 * (1/(0.08*(k:ℝ)^2)+2.654/k) + n/(start n k+width n k) - 0.49*n := by
  have hn : 0 < n := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hu : 0 < start n k := by unfold start; positivity
  have hb := (width_bounds hk hkn).2.2
  have hs : start n k + width n k ≤ 0.55 := by
    have hh : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn.le)
    unfold start
    nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
  have he (i : ℕ) :
      1/(start n k+4.4*((i:ℝ)/n)^2) = (n:ℝ)^2 * (1/(0.08*(k:ℝ)^2+4.4*(i:ℝ)^2)) := by
    unfold start
    field_simp
  have hh := sum_le_sum (s := range n) fun i hi => capped_aux hu hs hw
    (show (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 from ⟨by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast (mem_range.mp hi).le)⟩) hb
  simp_rw [he] at hh
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,
    ←mul_div_assoc,mul_one] at hh
  apply hh.trans
  exact sub_le_sub (add_le_add_left (mul_le_mul_of_nonneg_left
    (reciprocal_sum k (by positivity) n) (by positivity)) _) (correction hn)

private theorem ratio_aux {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    x/(0.08*x^2 + 0.70*x/(1+x/2)) - 0.49*x ≤ 1.52 := by
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [pow_nonneg hx.le 3]

theorem barrier_width (hk : 0 < k) (hkn : k < n) :
    (k:ℝ)/(n:ℝ)^2 * barrier n (start n k) (width n k) ≤ 12.5/k + 4.174 := by
  have hn : 0 < n := by omega
  have he : width n k = 0.70*((k:ℝ)/n)/(1+((k:ℝ)/n)/2) := by unfold width; field_simp
  have hh := ratio_aux (show 0 < (k:ℝ)/n by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hkn.le))
  rw [←he,←start] at hh
  refine (mul_le_mul_of_nonneg_left (barrier_sum hk hkn)
    (by positivity : 0 ≤ (k:ℝ)/(n:ℝ)^2)).trans ?_
  have h₁ : (k:ℝ)/(n:ℝ)^2 * ((n:ℝ)^2 * (1/(0.08*(k:ℝ)^2)+2.654/k)) =
      12.5/k + 2.654 := by field_simp; ring
  rw [mul_sub,mul_add,h₁]
  have h₂ : (k:ℝ)/(n:ℝ)^2 * (n/(start n k+width n k)) =
      ((k:ℝ)/n)/(start n k+width n k) := by
    rw [←mul_div_assoc]
    congr 1
    field_simp
  have h₃ : (k:ℝ)/(n:ℝ)^2 * (0.49*n) = 0.49*(k/n:ℝ) := by field_simp
  rw [h₂,h₃]
  linarith only [hh]

theorem barrier_lt (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) :
    (start n k + distance n k / 2) * barrier n (start n k) (width n k) < k := by
  have hn : 0 < n := by omega
  have hk' : (38:ℝ) ≤ k := by exact_mod_cast hk
  have hs := barrier_width (show 0 < k by omega) (show k < n by omega)
  have he : ((k:ℝ)/n)^2 * barrier n (start n k) (width n k) ≤ 12.5 + 4.174*k := by
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ))
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),←mul_assoc,
      ←mul_div_assoc,←sq,←div_pow] at hh
    linarith only [hh]
  unfold distance NearLarge.cutoff NearMiddle.d
  split
  · have hh : (207:ℝ) ≤ k := by exact_mod_cast (show 207 ≤ k by omega)
    unfold start at he ⊢
    linarith only [he,hh]
  · unfold start at he ⊢
    linarith only [he,hk']

#print axioms barrier_lt
end KiwiLean.R411.Collar
