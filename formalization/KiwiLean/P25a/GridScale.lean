import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring

/-! R407 §9. Optimizing the size of the coding square and paying for
the ordered list of distinguished points. -/
namespace KiwiLean.P25a
open Filter Real
set_option autoImplicit false


private theorem log_room : ∀ᶠ n : ℕ in atTop, 2*(log n)^2 ≤ (n:ℝ) := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop 0] with n small pos
  have hn : (0:ℝ) < n := by exact_mod_cast pos
  change (log n)^2 * exp (-log n) < 1/2 at small
  rw [exp_neg,exp_log hn,← div_eq_mul_inv,div_lt_iff₀ hn] at small
  linarith

private theorem scale_bound {n m : ℕ} (hn : (0:ℝ) < n) (hl : 1 ≤ log n)
    (room : 2*(log n)^2 ≤ (n:ℝ)) (size : (n:ℝ) / log n ≤ m) :
    (n:ℝ) / (2 * (log n)^2) * n ≤ ((↑(m^2-n : ℕ)):ℝ) := by
  have lp : 0 < log n := by linarith
  have s := pow_le_pow_left₀ (by positivity) size 2
  rw [div_pow,div_le_iff₀ (by positivity : 0 < log n ^ 2)] at s
  have cost : (↑(m^2:ℕ):ℝ) - n ≤ ↑(m^2-n:ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m^2 ≤ m^2-n+n by omega)
  apply le_trans _ cost
  rw [Nat.cast_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*log n^2)]
  nlinarith only [s, mul_le_mul_of_nonneg_right room hn.le]

theorem grid_scale_gap (F : ℕ → ℕ) (p l : ℕ)
    (tables : ∀ m n : ℕ, p+m*l ≤ n → ∃ d ≤ p+m*l,
      (m^2-n)^(n-d) ≤ F n * n.factorial) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (c*n/(log n)^2)^n ≤ (F n:ℝ) := by
  let H : ℝ := p + 2*(l:ℝ)
  let E := exp (2*H)
  have ep : 0 < E := exp_pos _
  refine ⟨1/(2*E),by positivity,?_⟩
  have lim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_room, eventually_gt_atTop 0, lim.eventually (eventually_ge_atTop 1),
    lim.eventually (eventually_ge_atTop H)] with n room pos hl hH
  change 1 ≤ log n at hl
  change H ≤ log n at hH
  have hn : (0:ℝ) < n := by exact_mod_cast pos
  have lp : 0 < log n := by linarith
  let m := ⌊(n:ℝ)/log n⌋₊+1
  have lo : (n:ℝ)/log n ≤ m := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one ((n:ℝ)/log n)).le
  have hi : (m:ℝ)*log n ≤ 2*n := by
    have fl := (le_div_iff₀ lp).mp (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/log n))
    dsimp [m]
    push_cast
    linarith [log_le_sub_one_of_pos hn]
  have pay : (↑(p+m*l:ℕ):ℝ)*log n ≤ H*n := by
    dsimp [H]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hn) (Nat.cast_nonneg (α:=ℝ) p),
      mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) l),Nat.cast_nonneg (α:=ℝ) p]
  have cap : p+m*l ≤ n := by
    have bound := pay.trans (mul_le_mul_of_nonneg_right hH hn.le)
    rw [mul_comm (log n)] at bound
    exact_mod_cast (le_of_mul_le_mul_right bound lp)
  obtain ⟨d,hd,count⟩ := tables m n cap
  let B := (n:ℝ)/(2*(log n)^2)
  have bp : 0 < B := by unfold B; positivity
  have anchor : (B*n)^d ≤ E^n := by
    have small : B ≤ n := div_le_self hn.le (by nlinarith)
    have hlog := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) lp.le).trans pay
    calc
      _ ≤ ((n:ℝ)^2)^d := pow_le_pow_left₀ (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_right small hn.le) d
      _ = exp ((d:ℝ)*(2*log n)) := by rw [exp_nat_mul,two_mul,exp_add,exp_log hn,sq]
      _ ≤ E^n := by
        unfold E
        rw [← exp_nat_mul,exp_le_exp]
        linarith
  have main : (B*n)^n ≤ ((F n:ℝ)*n^n)*E^n := by
    calc
      _ = (B*n)^(n-d)*(B*n)^d := by rw [← pow_add,Nat.sub_add_cancel (hd.trans cap)]
      _ ≤ ((↑(m^2-n:ℕ):ℝ)^(n-d))*E^n :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (scale_bound hn hl room lo) _) anchor
          (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        exact_mod_cast (count.trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow n)))) (by positivity)
  have base : 1/(2*E)*n/(log n)^2 = B/E := by unfold B; field_simp
  rw [base,div_pow,div_le_iff₀ (by positivity : 0 < E^n)]
  rw [mul_pow] at main
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^n)
  exact main.trans_eq (by ring)

#print axioms grid_scale_gap
end KiwiLean.P25a
