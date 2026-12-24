module

public import KiwiLean.P16a.DenseSplit
public import KiwiLean.P16a.DenseSizes
public import KiwiLean.P16a.DenseFirst
public import KiwiLean.P16a.DenseSecond

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics
open scoped Nat.Prime

/-- Both lower constructions matter between the logarithmic and transition scales. -/
theorem dense_equivalent {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    (hu : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => √(log n * log (log n)))) :
    (fun n => (f (π n+t n) n:ℝ)) ~[atTop] (fun n : ℕ =>
      let U := log ((n:ℝ)/t n)
      max (U/log (U/log (log n))) (4*U/log U)) := by
  have hl : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => log n) := by
    refine hu.trans_isBigO (isBigO_iff.mpr ⟨1,?_⟩)
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    rw [one_mul,Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),abs_of_pos h]
    apply (sqrt_le_iff.mpr ⟨h.le,?_⟩)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h]) h.le
  apply isLittleO_iff.mpr
  intro δ hd
  obtain ⟨s,hs,ε,he,hsize⟩ := dense_sizes ht hj hd
  filter_upwards [hsize,dense_split ht hj hu hs he,dense_first_lower ht hj hu δ hd,
    dense_second_lower ht hj hl hd] with n sz hsplit hf hg
  obtain ⟨hm,R,h₁,h₂,h₃,h₄⟩ := sz
  have hh := (Nat.cast_le.mpr (hsplit R h₁ h₂ h₃) : (f (π n+t n) n:ℝ) ≤ R).trans h₄
  rw [mul_assoc, mul_div_assoc] at hg
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  rw [abs_of_pos hm,abs_le]
  refine ⟨?_, by linarith⟩
  rcases le_total (log ((n:ℝ)/t n)/log (log ((n:ℝ)/t n)/log (log n)))
    (4*log ((n:ℝ)/t n)/log (log ((n:ℝ)/t n))) with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

end KiwiLean.P16a
