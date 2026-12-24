import KiwiLean.R007.TentAccumulation

/-! # Charging the global cut sum against disjoint four-cut contrasts -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

structure Tuning where
  J : ℕ
  a : ℝ
  jpos : 0 < J
  large : 4 * exp 2 ≤ J
  pos : 0 < a
  small : a ≤ 1/16
  cost : 4096*momentCost*a^2 ≤ loss J a/8

theorem tuning_exists : Nonempty Tuning := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (4*exp 2)
  have hj : 0 < J := by exact_mod_cast (show (0:ℝ) < J from lt_trans (by positivity) hJ)
  have ht : 0 < threshold J := by unfold threshold; positivity
  have hc := momentCost_nonneg
  let a := min (1/16) (threshold J/384 / (4096*momentCost + 1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨J,a,hj,hJ.le,ha,min_le_left ..,?_⟩
  have he : a*(4096*momentCost+1) ≤ threshold J/384 := (le_div_iff₀ (by positivity)).mp
    (min_le_right _ _)
  unfold loss
  nlinarith only [mul_le_mul_of_nonneg_right he ha.le,sq_nonneg a]

def Tuning.rate (t : Tuning) := loss t.J t.a / 8
theorem Tuning.rate_pos (t : Tuning) : 0 < t.rate :=
  div_pos (loss_range t.jpos t.pos (t.small.trans (by norm_num))).1 (by norm_num)
theorem Tuning.rate_small (t : Tuning) : t.rate ≤ 1/4 := by
  unfold Tuning.rate
  linarith [(loss_range t.jpos t.pos (t.small.trans (by norm_num))).2]

theorem peak_budget {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (t : Tuning) (m : ℕ) (hd : (t.J:ℝ)*4^m ≤ temperature n) (y : ℕ → ℝ) :
    (∑ u : atArea n, yes (4^m ≤ u.val.d) *
      exp (-t.a * ∑ j ∈ range m, |peak (gap u) j - y j|)) ≤
      C * partCount n * exp (-4*t.rate*m) := by
  let F (u : atArea n) := yes (4^m ≤ u.val.d) *
    exp (-t.a * ∑ j ∈ range m, |peak (gap u) j - y j|)
  let A := account (temperature n) t.J t.a m
  have ht := t.small.trans (show (1:ℝ)/16 ≤ 1 by norm_num)
  have he (u : atArea n) : (∑ b, F (shuffle b u)) ≤ (2:ℝ)^n.sqrt * A u.val := by
    have hh (b : Bits n.sqrt) : (shuffle b u).val.d = u.val.d := rfl
    by_cases hu : 4^m ≤ u.val.d
    · simp only [F,hh,yes_true hu,one_mul,peak_shuffle]
      exact peak_product t.jpos t.pos ht u y m hu
    simp only [F,hh,yes_false hu,zero_mul,sum_const_zero]
    exact mul_nonneg (by positivity) (account_nonneg t.jpos t.pos ht ..)
  have hh := sum_le_sum (s:=univ) (fun u _ => he u)
  rw [sum_permuted,← mul_sum] at hh
  apply (le_of_mul_le_mul_left hh (show (0:ℝ)<2^n.sqrt by positivity)).trans
  apply ((paid_account (initial hc h) t.jpos t.large t.pos ht m hd).price n).trans
  rw [mul_right_comm _ (_^m),mul_assoc _ (exp _) (exp _),← exp_add,neg_div,neg_add_cancel,
    exp_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc (partCount_pos n)).le
  have hv := (loss_range t.jpos t.pos ht).2
  rw [mul_comm _ (m:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by linarith) _ _
  apply le_trans _ (Real.add_one_le_exp _)
  unfold Tuning.rate
  linarith

def beats {n : ℕ} (f : ℕ → ℝ) (m : ℕ) (u : atArea n) :=
  4^m ≤ u.val.d ∧ ∀ i ≤ 4^m, f i ≤ gap u i

theorem beats_count {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (t : Tuning) (m : ℕ) (hd : (t.J:ℝ)*4^m ≤ temperature n) (f : ℕ → ℝ) :
    (∑ u : atArea n, yes (beats f m u)) ≤
      C * partCount n * exp (2048*momentCost*t.a^2*m) * exp (-t.a * level f m) *
        exp (-2*t.rate*m) + C * partCount n * exp (-2*t.rate*m) := by
  have he (u : atArea n) : yes (beats f m u) ≤
      exp (t.a * level (gap u) m) * exp (-t.a * level f m) * exp (-2*t.rate*m) +
      yes (4^m ≤ u.val.d) * exp (-t.a * ∑ j ∈ range m, |peak (gap u) j - peak f j|) *
        exp (2*t.rate*m) := by
    by_cases hu : beats f m u
    · rw [yes_true hu,yes_true hu.1,one_mul,← exp_add,← exp_add,← exp_add]
      rcases le_total (2*t.rate*m) (t.a*(level (gap u) m - level f m)) with hl|hl
      · apply le_add_of_le_of_nonneg _ (exp_pos _).le
        rw [Real.one_le_exp_iff]
        linarith
      apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left (level_majorizes _ _ _ hu.2) t.pos.le]
    rw [yes_false hu]
    exact add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (yes_nonneg _) (exp_pos _).le) (exp_pos _).le)
  apply (sum_le_sum (s:=univ) (fun u _ => he u)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul]
  apply add_le_add
  · have hh := level_mgf hc h m (show |t.a| ≤ 1/16 by rw [abs_of_pos t.pos]; exact t.small)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (exp_pos _).le) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (peak_budget hc h t m hd (peak f)) (exp_pos _).le).trans_eq
  rw [mul_assoc _ (exp _) (exp _),← exp_add]
  ring_nf

#print axioms beats_count
end KiwiLean.R007.Switch.Pressure
