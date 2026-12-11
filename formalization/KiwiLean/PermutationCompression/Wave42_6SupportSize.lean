import KiwiLean.PermutationCompression.Wave42_6SparseProbability

namespace KiwiLean.Wave42_6

/-- Twice a floor chooses an even block size with combined support between
one quarter and one half of the ambient square-root scale. -/
theorem exists_sparse_support_size {d p : ℕ} (hd : 64 ≤ d) (hp : 0 < p)
    (hsmall : (p : ℝ) ≤ Real.sqrt d / 4) :
    ∃ h : ℕ, 0 < h ∧ p*(2*h) ≤ d ∧
      (d : ℝ)/16 ≤ (p*(2*h) : ℝ)^2 ∧
      (p*(2*h) : ℝ)^2 ≤ (d : ℝ)/4 ∧
      2*(p : ℝ)/Real.sqrt d ≤ (1 : ℝ)/(2*h : ℝ) := by
  let r := Real.sqrt (d : ℝ)
  let x := r / (4*(p : ℝ))
  let h := ⌊x⌋₊
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hD : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hr8 : 8 ≤ r := by
    change 8 ≤ Real.sqrt (d : ℝ)
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by convert hD using 1; norm_num)
  have hrSq : r^2=(d : ℝ) := Real.sq_sqrt (by positivity)
  have hx1 : 1 ≤ x := (le_div_iff₀ (by positivity)).mpr (by
    change (p : ℝ) ≤ r/4 at hsmall
    linarith)
  have hh1 : 1 ≤ h := (Nat.le_floor_iff (by linarith : 0≤x)).mpr (by norm_num; exact hx1)
  have hhR : (1:ℝ) ≤ h := by exact_mod_cast hh1
  have hhU : (h : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hhLo : x / 2 ≤ h := by linarith [Nat.lt_floor_add_one x]
  have hQU : (p*(2*h) : ℝ) ≤ r/2 := by
    have H := (le_div_iff₀ (show 0<4*(p:ℝ) by positivity)).mp hhU
    nlinarith
  have hQL : r/4 ≤ (p*(2*h) : ℝ) := by
    have HX : x * (4*(p : ℝ)) = r := div_mul_cancel₀ _ (by positivity)
    have H := mul_le_mul_of_nonneg_right hhLo (show 0≤4*(p : ℝ) by positivity)
    nlinarith
  have hQn : (0:ℝ) ≤ p*(2*h) := by positivity
  have hQd : (p*(2*h) : ℝ) ≤ d := by nlinarith
  refine ⟨h,by omega,by exact_mod_cast hQd,?_,?_,?_⟩
  · have H := sq_le_sq' (show -(p*(2*h) : ℝ) ≤ r/4 by linarith) hQL
    nlinarith
  · have H := sq_le_sq' (show -(r/2) ≤ (p*(2*h) : ℝ) by linarith) hQU
    nlinarith
  · apply (le_div_iff₀ (show 0<(2*h : ℝ) by positivity)).mpr
    change (2*(p : ℝ))/r*(2*h : ℝ) ≤ 1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<r by linarith)).mpr
    linarith

#print axioms exists_sparse_support_size
end KiwiLean.Wave42_6
