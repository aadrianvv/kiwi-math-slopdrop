module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Passing from block estimates to the two discrepancy rates for nets. -/
@[expose] public section
namespace KiwiLean.P15c

/-- Choose the largest affordable integer block length. When this length
falls below the block argument's threshold, the half-unit bound suffices. -/
theorem rescale {s m t : ℕ} {D : ℝ} (hs : 3 ≤ s) (hD : 1/2 ≤ D)
    (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ L : ℕ, B*(t+1) ≤ L → A*(t+1)*L ≤ m →
      (L : ℝ)^(s-1) ≤ C*D*((t : ℝ)+1)^(s-1)) :
    ((m : ℝ)/((t : ℝ)+1)^2)^(s-1) ≤ 2*C*(2*(A : ℝ)*B)^(s-1)*D := by
  have ha : 0 < A := hA
  have hb : 0 < B := hB
  have hCD : 1 ≤ 2 * C * D := by
    linarith only [mul_le_mul hC hD (by norm_num) (zero_le_one.trans hC)]
  have finish (x : ℝ) (hx : 0 ≤ x)
      (hm : (m : ℝ)/((t : ℝ)+1)^2 ≤ 2*(A : ℝ)*B*x)
      (hp : x^(s-1) ≤ 2*C*D) :
      ((m : ℝ)/((t : ℝ)+1)^2)^(s-1) ≤ 2*C*(2*(A : ℝ)*B)^(s-1)*D := by
    have hpow := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (show s - 1 ≠ 0 by omega)).mpr hm
    rw [mul_pow] at hpow
    exact hpow.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring))
  let L := m / (A * (t + 1))
  have hak : 0 < A * (t + 1) := by positivity
  by_cases hL : B * (t + 1) ≤ L
  · have hLp : 1 ≤ L := (show 0 < B * (t + 1) by positivity).trans_le hL
    have hm : m ≤ 2 * A * B * L * (t + 1) := by
      calc
        m ≤ A * (t + 1) * (L + 1) := (Nat.lt_mul_div_succ m hak).le
        _ ≤ A * (t + 1) * (2 * L) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * A * L * (t + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb))
    refine finish (L / ((t : ℝ) + 1)) (by positivity) ?_ ?_
    · have hmr : (m : ℝ) ≤ 2 * A * B * (L : ℝ) * (t + 1) := by exact_mod_cast hm
      field_simp
      linarith only [hmr]
    · rw [div_pow]
      have h' := (div_le_iff₀ (by positivity)).mpr (h L hL (Nat.mul_div_le _ _))
      exact h'.trans (by linarith only [hCD])
  · have hm : m < B * (t + 1) * (A * (t + 1)) :=
      (Nat.div_lt_iff_lt_mul hak).mp (lt_of_not_ge hL)
    refine finish 1 zero_le_one ?_ (by rwa [one_pow])
    have hmr : (m : ℝ) < B * ((t : ℝ) + 1) * (A * ((t : ℝ) + 1)) := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity)]
    linarith only [hmr, Nat.cast_nonneg (α := ℝ) m]

private lemma half_le_log {q : ℕ} (hq : 2 ≤ q) : 1 / 2 ≤ Real.log q := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  exact le_trans (by linarith only [h])
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq))

/-- For t at most 2s log m, use the block bound. Beyond that point
the empty-box bound gives at least the s-th power of m. -/
theorem uniform_log {s m t q : ℕ} {D C : ℝ} (hs : 3 ≤ s) (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hD : 0 ≤ D) (h1 : (q : ℝ)^t ≤ C*D)
    (h2 : ((m : ℝ)/((t : ℝ)+1)^2)^(s-1) ≤ C*D) :
    ((m : ℝ)/(1+Real.log m)^2)^(s-1) ≤ (2*s : ℝ)^(2*(s-1))*C*D := by
  have hm' : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_nonneg hm'
  have hs' : 1 ≤ 2 * (s : ℝ) := by exact_mod_cast (show 1 ≤ 2 * s by omega)
  have hC : 0 ≤ C := by
    by_contra! h
    exact (show 0 < (q : ℝ)^t by positivity).not_ge
      (h1.trans (mul_nonpos_of_nonpos_of_nonneg h.le hD))
  by_cases ht : (t : ℝ) ≤ 2 * s * Real.log m
  · have hsize : (t : ℝ) + 1 ≤ 2 * s * (1 + Real.log m) := by linarith only [ht, hs']
    have hsq := pow_le_pow_left₀ (by positivity) hsize 2
    have h : (m : ℝ) / (1 + Real.log m)^2 ≤ (2 * s : ℝ)^2 * (m / ((t : ℝ)+1)^2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) m)]
    rw [pow_mul, mul_assoc]
    exact (pow_le_pow_left₀ (by positivity) h (s-1)).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left h2 (by positivity)))
  · have hg : (m : ℝ)^s ≤ (q : ℝ)^t := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      linarith only [ht, mul_le_mul_of_nonneg_left (half_le_log hq) (Nat.cast_nonneg (α := ℝ) t)]
    calc
      _ ≤ (m : ℝ)^(s-1) := pow_le_pow_left₀ (by positivity)
        (div_le_self (by positivity) (one_le_pow₀ (by linarith only [hl]))) _
      _ ≤ (m : ℝ)^s := pow_le_pow_right₀ hm' (Nat.sub_le _ _)
      _ ≤ C*D := hg.trans h1
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hC (one_le_pow₀ hs')) hD

end KiwiLean.P15c
