import KiwiLean.R007.PeakPenalty
import KiwiLean.R007.ComparisonUpper

/-! # Exact-area decay in the number of four-cut tests -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

private theorem rate1 (t : Tuning) (m : ℕ) :
    exp (2048*momentCost*t.a^2*m) * exp (-2*t.rate*m) ≤ exp (-t.rate*m) := by
  rw [← exp_add,exp_le_exp]
  have hh : 2048*momentCost*t.a^2 ≤ t.rate := by
    unfold Tuning.rate
    linarith [t.cost,mul_nonneg momentCost_nonneg (sq_nonneg t.a)]
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) m)]

private theorem rate2 (t : Tuning) (m : ℕ) :
    exp (2048*momentCost*t.a^2*m) * exp (2048*momentCost*(-t.a)^2*m) * exp (-2*t.rate*m) ≤
      exp (-t.rate*m) := by
  rw [← exp_add,← exp_add,exp_le_exp,neg_sq]
  unfold Tuning.rate
  linarith [mul_le_mul_of_nonneg_right t.cost (Nat.cast_nonneg (α:=ℝ) m)]

private theorem rate0 (t : Tuning) (m : ℕ) : exp (-2*t.rate*m) ≤ exp (-t.rate*m) := by
  rw [exp_le_exp]
  linarith [mul_nonneg t.rate_pos.le (Nat.cast_nonneg (α:=ℝ) m)]

theorem short_bound {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (t : Tuning) (m : ℕ) (hd : ((2*4^m+1+(4^m+1)*4^m:ℕ):ℝ) ≤ 2*temperature n) :
    (∑ u : atArea n, yes (u.val.d < 4^m)) ≤ C * exp 2 * partCount n * exp (-t.rate*m) := by
  have hp := partCount_pos n
  have he := short_side_count hc h hd
  push_cast at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^m by positivity)
  apply he.trans
  rw [mul_left_comm _ (C * exp 2 * partCount n),mul_comm _ (m:ℝ),exp_nat_mul,← mul_pow]
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_pow₀ (by linarith [Real.add_one_le_exp (-t.rate),t.rate_small])

theorem conjugate_bound {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (t : Tuning) (m : ℕ) (hl : (t.J:ℝ)*4^m ≤ temperature n)
    (hd : ((2*4^m+1+(4^m+1)*4^m:ℕ):ℝ) ≤ 2*temperature n) :
    (conjugateProbability n).toReal ≤ (2*C+C*exp 2)*exp (-t.rate*m) := by
  let P (u : atArea n) := gapTests (fun _ => 0) u.val
  have hp := partCount_pos n
  have hz (u : atArea n) : yes (P u) ≤
      yes (u.val.d < 4^m) + yes (beats (fun _ => 0) m u) := by
    by_cases h' : u.val.d < 4^m
    · rw [yes_true h']
      exact (yes_le_one _).trans (le_add_of_nonneg_right (yes_nonneg _))
    apply le_add_of_nonneg_of_le (yes_nonneg _)
    apply yes_mono
    intro hu
    refine ⟨le_of_not_gt h',?_⟩
    intro k hk
    have H := hu k (hk.trans (le_of_not_gt h'))
    rw [Nat.add_zero] at H
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr H)) (temperature_pos n).le
  have he : (∑ u, yes (P u)) = (Nat.card {u // P u}:ℝ) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [yes]
  rw [conjugate_conditional_probability (originalTilt n),conditional_cuts,
    div_le_iff₀ hp,← he]
  apply (sum_le_sum (s:=univ) (fun u _ => hz u)).trans
  rw [sum_add_distrib]
  apply (add_le_add (short_bound hc h t m hd)
    (beats_count hc h t m hl (fun _ => 0))).trans
  rw [show level (fun _ => 0) m = 0 by simp [level],mul_zero,exp_zero,mul_one]
  linear_combination C * partCount n * rate1 t m + C * partCount n * rate0 t m

private theorem implies_beats {n m : ℕ} (u v : atArea n)
    (h : codeDominates (u,v)) (hu : 4^m ≤ u.val.d) (hv : 4^m ≤ v.val.d) :
    beats (gap u) m v := by
  refine ⟨hv,?_⟩
  intro i hi
  have hx := hi.trans hu
  have hy := hi.trans hv
  have he : u.val.area = v.val.area := Eq.trans u.property (Eq.symm v.property)
  have hc := (pair_array_comparison _ _ he).mp h
  have hxy := hx.trans (le_max_left u.val.d v.val.d)
  have ha := hc.1 i hxy
  have hb := hc.2 i hxy
  simp only [DurfeeCode.rowTest,DurfeeCode.colTest,ite_eq_left hx,ite_eq_left hy] at ha hb
  have hw : (cappedMass i u.val.counts.2:ℝ) + cappedMass i v.val.counts.1 ≤
      cappedMass i v.val.counts.2 + cappedMass i u.val.counts.1 := by
    exact_mod_cast (show cappedMass i u.val.counts.2 + cappedMass i v.val.counts.1 ≤
      cappedMass i v.val.counts.2 + cappedMass i u.val.counts.1 by omega)
  unfold gap
  exact div_le_div_of_nonneg_right (by linarith only [hw]) (temperature_pos n).le

theorem ordered_bound {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (t : Tuning) (m : ℕ) (hl : (t.J:ℝ)*4^m ≤ temperature n)
    (hd : ((2*4^m+1+(4^m+1)*4^m:ℕ):ℝ) ≤ 2*temperature n) :
    (orderedProbability n).toReal ≤ (C^2+C+2*C*exp 2)*exp (-t.rate*m) := by
  have hp := partCount_pos n
  have hz (u v : atArea n) : yes (codeDominates (u,v)) ≤
      (yes (u.val.d < 4^m) + yes (v.val.d < 4^m)) + yes (beats (gap u) m v) := by
    by_cases hu : u.val.d < 4^m
    · rw [yes_true hu]
      exact ((yes_le_one _).trans (le_add_of_nonneg_right (yes_nonneg _))).trans
        (le_add_of_nonneg_right (yes_nonneg _))
    by_cases hv : v.val.d < 4^m
    · rw [yes_true hv]
      exact ((yes_le_one _).trans (le_add_of_nonneg_left (yes_nonneg _))).trans
        (le_add_of_nonneg_right (yes_nonneg _))
    exact le_add_of_nonneg_of_le (add_nonneg (yes_nonneg _) (yes_nonneg _))
      (yes_mono (fun g => implies_beats _ _ g (le_of_not_gt hu) (le_of_not_gt hv)))
  have he : (∑ z : atArea n × atArea n, yes (codeDominates z)) = (Nat.card (Ordered n):ℝ) := by
    change _ = (Nat.card {z : atArea n × atArea n // codeDominates z}:ℝ)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [yes]
  rw [ordered_fraction,div_le_iff₀ (sq_pos_of_pos hp),← he,Fintype.sum_prod_type]
  apply (sum_le_sum (s:=univ) (fun u _ => sum_le_sum (s:=univ) fun v _ => hz u v)).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,area_count_eq]
  have hb := sum_le_sum (s:=univ) (fun u : atArea n => fun _ => beats_count hc h t m hl (gap u))
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul,area_count_eq] at hb
  have hh := level_mgf hc h m (show |-t.a| ≤ 1/16 by rw [abs_neg,abs_of_pos t.pos]; exact t.small)
  have hs := short_bound hc h t m hd
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hp.le)
    (mul_le_mul_of_nonneg_left hs hp.le)) hb).trans
  linear_combination C * partCount n * exp (2048*momentCost*t.a^2*m) * exp (-2*t.rate*m) * hh +
    C^2 * partCount n^2 * rate2 t m + C * partCount n^2 * rate0 t m

#print axioms ordered_bound
#print axioms conjugate_bound
end KiwiLean.R007.Switch.Pressure
