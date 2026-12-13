import KiwiLean.P4b.GridEstimate
import KiwiLean.P4b.TransferPrinciple

/-! Away from the diagonal a sufficiently sparse sample has arbitrarily
small covariance relative to a less sparse sample of the same process. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def latticeTime {n : ℕ} (i : Fin n) : ℝ := 2*i.val

theorem latticeTime_sep {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    1 < |latticeTime i - latticeTime j| := by
  unfold latticeTime
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith [neg_le_abs (2*(i.val:ℝ)-2*j.val)]
  have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
  linarith [le_abs_self (2*(i.val:ℝ)-2*j.val)]

theorem sparse_scale {h ε : ℝ} (hh : 0 < h) (hh' : h < 1) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → R h (c*t) ≤ ε * R h t := by
  let m := min h (1-h)
  have hm : 0 < m := lt_min hh (sub_pos.mpr hh')
  let c := (h+20/ε)/m
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro t ht
  have ht' : 0 < t := by linarith
  have h₀ : m*c = h+20/ε := mul_div_cancel₀ _ hm.ne'
  have ht₀ := (R_estimate hh hh' (show m ≤ h from min_le_left _ _)
    (min_le_right _ _) (mul_pos hc ht')).2
  refine ht₀.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (R_lower hh hh' ht'.le) he.le))
  unfold mode
  rw [← mul_assoc,neg_mul,h₀,show -(h + 20/ε)*t = -h*t - 20/ε*t by ring,exp_sub]
  have hq : 20 ≤ ε * exp (20/ε*t) := by
    rw [mul_comm,← div_le_iff₀ he]
    exact (le_mul_of_one_le_right (by positivity) ht).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [← mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hq (exp_pos (-h*t)).le]

theorem sparse_cost {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
      (∑ i, ∑ j, w i * w j * R h |latticeTime i - latticeTime j|) ≤
        C * ∑ i, ∑ j, w i * w j * (if i = j then 1 else 0) := by
  obtain ⟨C,hC,hE⟩ := Gauss.grid_domination (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)<10 by norm_num) (lt_min hh (sub_pos.mpr hh'))
  refine ⟨C,hC,?_⟩
  intro n
  refine hE latticeTime (fun i j ↦ if i = j then 1 else 0)
    (fun i j ↦ R h |latticeTime i - latticeTime j|) (fun i j ↦ by split <;> norm_num) ?_ ?_
  · intro i j hij
    have : i = j := by by_contra hn; exact (latticeTime_sep hn).not_ge hij
    simp [this]
  intro i j
  by_cases h : i = j
  · simp [h,R_zero hh]
  exact (R_estimate hh hh' (min_le_left _ _) (min_le_right _ _)
    (lt_trans zero_lt_one (latticeTime_sep h))).2

#print axioms sparse_scale
#print axioms sparse_cost
end
end KiwiLean.P4b
