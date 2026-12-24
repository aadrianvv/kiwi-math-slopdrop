import KiwiLean.P5a.SpreadSplit

/-! A geometric test function pays for the cap on every level.
No concentration or martingale stopping argument is needed. -/
namespace KiwiLean.P5a.Forest.Spread
noncomputable section

def base (B a : ℕ) : ℝ := 1 - 1 / ((B:ℝ)*a)

theorem base_bounds {B a : ℕ} (hB : 2 ≤ B) (ha : 0 < a) :
    0 < base B a ∧ base B a ≤ 1 := by
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hh : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (1:ℝ) < B*a := by nlinarith
  exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr hp),sub_le_self _ (by positivity)⟩

theorem shortfall (A : ℝ) (hA : 0 < A) {p : ℝ} (hp : 0 ≤ p) (he : p = 1 - 1/A)
    (k : ℕ) : A ≤ k + A*p^k := by
  have hh := one_add_mul_sub_le_pow (by linarith : -1 ≤ p) k
  rw [he] at hh ⊢
  have ht := mul_le_mul_of_nonneg_left hh hA.le
  have hm : A*(1+k*((1-1/A)-1)) = A-k := by field_simp; ring
  linarith only [hm,ht]

theorem half (A : ℝ) (hA : 0 < A) {p : ℝ} (hp : 0 ≤ p) (he : p = 1 - 1/A)
    {k : ℕ} (hk : (k:ℝ) ≤ A) : (k:ℝ)/2 + A*p^k ≤ A := by
  have h₁ := one_add_mul_le_pow (by linarith [one_div_pos.mpr hA] : -2 ≤ 1/A) k
  have h₂ : (1+1/A)*p ≤ 1 := by rw [he]; nlinarith [sq_nonneg (1/A)]
  have hu := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp k)
  rw [← mul_pow] at hu
  have ht := hu.trans (pow_le_one₀ (by positivity) h₂)
  have he' : (1+(k:ℝ)*(1/A))*p^k*A = (A+k)*p^k := by field_simp
  have hh := mul_le_mul_of_nonneg_right ht hA.le
  rw [he',one_mul] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A+k by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hA.le,
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) k)]

theorem generation_base {B a : ℕ} (hB : 2 ≤ B) (ha : 0 < a) :
    0 ≤ generationPGF 1 (base B a) ∧ generationPGF 1 (base B a) ≤ base B (a+1) := by
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hh : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hp : 0 < (B:ℝ)*a := by positivity
  have he : generationPGF 1 (base B a) = 1 - 1/((B:ℝ)*a+1) := by
    unfold generationPGF base
    rw [Nat.cast_one,one_mul,sub_sub_cancel]
    field_simp
  rw [he,base,Nat.cast_succ]
  refine ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)),?_⟩
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _

theorem risk_step {B a : ℕ} (hB : 2 ≤ B) (ha : 0 < a) (k : ℕ) :
    (B:ℝ)*a * generationPGF 1 (base B a)^k ≤
      (B:ℝ)*(a+1) * base B (a+1)^(B+k) := by
  obtain ⟨hg,hg'⟩ := generation_base hB ha
  have hp := (base_bounds hB (Nat.succ_pos a)).1
  have hb : 0 < B := by omega
  have hh := shortfall ((B:ℝ)*(a+1)) (by positivity)
    hp.le (by rw [base,Nat.cast_succ]) B
  rw [pow_add,← mul_assoc]
  exact mul_le_mul (by linarith only [hh]) (pow_le_pow_left₀ hg hg' k)
    (pow_nonneg hg k) (by positivity)

#print axioms risk_step
#print axioms half
end
end KiwiLean.P5a.Forest.Spread