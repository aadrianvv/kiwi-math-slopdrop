import KiwiLean.R199.CrossingGammaDef
import KiwiLean.R199.CrossingTriangle

/-!
# R199: calculus of the Hall comparison curve

Its derivative is 4 log(t/a-1)/t. The gap below log t has a single
interior maximum; its minimum occurs at one of the endpoints.
Integration by parts gives both the exact Hall identity and the
small total area required for the low-mass error budget.
-/

namespace KiwiLean.R199.Crossing

open Real MeasureTheory Upper Hall
noncomputable section

private theorem left_val : 2*a/a-1 = 1 := by rw [mul_div_cancel_right₀ _ a_pos.ne']; norm_num

private theorem right_val : b/a-1 = B := by rw [b,← inv_a]; field_simp [a_pos.ne']; ring

private theorem arg_mono : Monotone fun t => t/a-1 :=
  fun _ _ h => sub_le_sub (div_le_div_of_nonneg_right h a_pos.le) le_rfl

private theorem arg_lower {t : ℝ} (ht : 2*a ≤ t) : 1 ≤ t/a-1 := left_val.ge.trans (arg_mono ht)

private theorem arg_pos {t : ℝ} (ht : 2*a ≤ t) : 0 < t/a-1 :=
  zero_lt_one.trans_le (arg_lower ht)

private theorem log_arg_upper {t : ℝ} (lo : 2*a ≤ t) (hi : t ≤ b) : log (t/a-1) ≤ 1/2 :=
  (log_le_log (arg_pos lo) ((arg_mono hi).trans_eq right_val)).trans_eq log_B

private theorem deriv_H {x : ℝ} (h : 0 < x) :
    HasDerivAt H (log x / (x+1)) x := by
  let f := fun t : ℝ => log t / (t+1)
  have hc : ∀ t ∈ Set.Ioi (0:ℝ), ContinuousAt f t := by
    intro t ht
    have hp : 0 < t := ht
    exact (continuousAt_log hp.ne').div (continuousAt_id.add continuousAt_const) (by
      change t+1 ≠ 0; positivity)
  have hi : IntervalIntegrable f volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one h) ht.1
    exact (hc t ht').continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc x h) (hc x h)

theorem gamma_deriv {t : ℝ} (lo : 2*a ≤ t) :
    HasDerivAt gamma (4*log (t/a-1)/t) t := by
  have h := (deriv_H (arg_pos lo)).comp t (((hasDerivAt_id' t).div_const a).sub_const 1)
  have tp := (zero_lt_one.trans one_two_a).trans_le lo
  convert h.const_mul 4 using 1 <;> try rfl
  rw [sub_add_cancel]
  field_simp [a_pos.ne']

theorem gamma_cont : ContinuousOn gamma (Set.Icc (2*a) b) :=
  fun _ ht => (gamma_deriv ht.1).continuousAt.continuousWithinAt

theorem gamma_mono : MonotoneOn gamma (Set.Icc (2*a) b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) gamma_cont
    (f' := fun t => 4*log (t/a-1)/t)
  · exact fun _ ht => (gamma_deriv (interior_subset ht).1).hasDerivWithinAt
  · intro t ht
    have lo := (interior_subset ht).1
    exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg (arg_lower lo)))
      ((zero_lt_one.trans one_two_a).le.trans lo)

theorem gamma_nonneg {t : ℝ} (lo : 2*a ≤ t) : 0 ≤ gamma t := by
  have up : 1 ≤ t/a-1 := arg_lower lo
  have nn : 0 ≤ H (t/a-1) := intervalIntegral.integral_nonneg up (fun x hx =>
    div_nonneg (log_nonneg hx.1) (by linarith [hx.1]))
  exact mul_nonneg (by norm_num) nn

private theorem model_deriv (A : ℝ) {t : ℝ} (lo : 2*a ≤ t) :
    HasDerivAt (fun x => A*log x-gamma x) ((A-4*log (t/a-1))/t) t := by
  have tp := (zero_lt_one.trans one_two_a).trans_le lo
  convert ((hasDerivAt_log tp.ne').const_mul A).sub (gamma_deriv lo) using 1
  ring

theorem model_mono : MonotoneOn (fun t => 2*log t - gamma t) (Set.Icc (2*a) b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun t => (2-4*log (t/a-1))/t)
    (fun _ ht => (model_deriv 2 ht.1).continuousAt.continuousWithinAt)
    (fun _ ht => (model_deriv 2 (interior_subset ht).1).hasDerivWithinAt) ?_
  intro t ht
  obtain ⟨lo,hi⟩ := interior_subset ht
  exact div_nonneg (by linarith [log_arg_upper lo hi]) ((zero_lt_one.trans one_two_a).le.trans lo)

theorem gamma_gap {t : ℝ} (lo : 2*a ≤ t) (hi : t ≤ b) : 1/8 ≤ log t - gamma t := by
  have deriv {x : ℝ} (hx : 2*a ≤ x) :
      HasDerivAt (fun u => log u-gamma u) ((1-4*log (x/a-1))/x) x := by
    simpa only [one_mul] using model_deriv 1 hx
  rcases le_total (4*log (t/a-1)) 1 with h|h
  · have inc : MonotoneOn (fun x => log x-gamma x) (Set.Icc (2*a) t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun x => (1-4*log (x/a-1))/x)
        (fun _ hx => (deriv hx.1).continuousAt.continuousWithinAt)
        (fun _ hx => (deriv (interior_subset hx).1).hasDerivWithinAt) ?_
      intro x hx
      obtain ⟨u,v⟩ := interior_subset hx
      exact div_nonneg (by linarith [log_le_log (arg_pos u) (arg_mono v)])
        ((zero_lt_one.trans one_two_a).le.trans u)
    apply le_trans _ (inc (Set.left_mem_Icc.mpr lo) (Set.right_mem_Icc.mpr lo) lo)
    dsimp only
    rw [log_two_a,gamma,left_val,show H 1 = 0 by simp [H]]
    linarith [log_two_gt_d9]
  · have dec : AntitoneOn (fun x => log x-gamma x) (Set.Icc t b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun x => (1-4*log (x/a-1))/x)
        (fun _ hx => (deriv (lo.trans hx.1)).continuousAt.continuousWithinAt)
        (fun _ hx => (deriv (lo.trans (interior_subset hx).1)).hasDerivWithinAt) ?_
      intro x hx
      have u := (interior_subset hx).1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [log_le_log (arg_pos lo) (arg_mono u)])
        (((zero_lt_one.trans one_two_a).le.trans lo).trans u)
    apply le_trans _ (dec (Set.left_mem_Icc.mpr hi) (Set.right_mem_Icc.mpr hi) hi)
    dsimp only
    rw [gamma,right_val]
    linarith [hallD_precise,hall_eq,log_b]

private def gammaPrimitive (t : ℝ) := t * gamma t - 2*a*J (t/a-1)

private theorem gamma_primitive {t : ℝ} (lo : 2*a ≤ t) :
    HasDerivAt gammaPrimitive (gamma t) t := by
  have g := (J_deriv (arg_pos lo)).comp t (((hasDerivAt_id' t).div_const a).sub_const 1)
  have tp := (zero_lt_one.trans one_two_a).trans_le lo
  convert (((hasDerivAt_id' t).mul (gamma_deriv lo)).sub (g.const_mul (2*a))) using 1 <;> try rfl
  field_simp [a_pos.ne']
  ring

theorem gamma_integral : (∫ t in 2*a..b, gamma t) = 4*b*H B+2-4*a := by
  have hi : IntervalIntegrable gamma volume (2*a) b :=
    (show ContinuousOn gamma (Set.uIcc (2*a) b) by rw [Set.uIcc_of_le two_a_b.le]; exact gamma_cont).intervalIntegrable
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (2*a) b) : HasDerivAt gammaPrimitive (gamma t) t := by
    rw [Set.uIcc_of_le two_a_b.le] at ht
    exact gamma_primitive ht.1
  have eq : a*B = 1 := by rw [← inv_a,mul_inv_cancel₀ a_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  unfold gammaPrimitive gamma
  rw [right_val,left_val,J_one,J,log_B,show H 1 = 0 by simp [H]]
  linarith

theorem gamma_identity : 2*(1-a)+J b-(∫ t in 2*a..b, gamma t) = b*hallD := by
  rw [gamma_integral,hall_eq,J]
  unfold b; ring

theorem gamma_area : (∫ t in 2*a..b, gamma t) ≤ 1/20 := by
  rw [gamma_integral]
  have h : H B ≤ 7/96 := hall_integral_precise
  have up := mul_le_mul_of_nonneg_left h b_pos.le
  unfold b at *
  linarith [a_tight.1]

end
end KiwiLean.R199.Crossing
