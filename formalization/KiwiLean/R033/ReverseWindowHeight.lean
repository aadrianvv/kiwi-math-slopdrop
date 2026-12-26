import KiwiLean.R033.ReverseWindowChain

/-! The row height is weighted in the uncut dyadic geometry. Moving
the lowest active row by at most one octave costs a factor of √2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reverseSlabHeight (F : FBM (1/2)) (l s : ℝ) (i j : ℕ) (w : F.Ω) :=
  2 * blockHeight F (reverseLevel l s (i+1)) w *
    exp (-|reverseClock s i - reverseClock s j|/2)

def reverseWindowHeight (F : FBM (1/2)) (l s : ℝ) (K j : ℕ) (w : Fin K → F.Ω) :=
  ∑ i : Fin K, reverseSlabHeight F l s i.val j (w i)

theorem reverseSlabHeight_nonneg (F : FBM (1/2)) (l s : ℝ) (i j : ℕ) (w : F.Ω) :
    0 ≤ reverseSlabHeight F l s i j w :=
  mul_nonneg (mul_nonneg (by norm_num) (blockHeight_nonneg ..)) (exp_pos _).le

theorem reverseWindowHeight_nonneg (F : FBM (1/2)) (l s : ℝ) (K j : ℕ) (w : Fin K → F.Ω) :
    0 ≤ reverseWindowHeight F l s K j w :=
  Finset.sum_nonneg fun _ _ => reverseSlabHeight_nonneg ..

theorem reverseSlab_active {l s : ℝ} {i : ℕ}
    (lt : reverseLevel l s (i+1) < reverseLevel l s i) :
    log (reverseLevel l s (i+1)) ≤ reverseClock s i := by
  have H := exp_lt_exp.mp lt
  have h : l < reverseClock s i := by
    by_contra! h
    rw [max_eq_left h] at H
    exact H.not_ge (le_max_left ..)
  rw [reverseLevel,log_exp]
  exact max_le h.le (reverseClock_step s i).le

theorem reverseSlabHeight_bound (F : FBM (1/2)) {l s : ℝ} {i : ℕ}
    (lt : reverseLevel l s (i+1) < reverseLevel l s i) (j : ℕ) (w : F.Ω) :
    let a := reverseLevel l s (i+1)
    sqrt 2 * blockHeight F a w * exp (-|log a - reverseClock s j|/2) ≤
      reverseSlabHeight F l s i j w := by
  intro a
  have U : log a ≤ reverseClock s i := reverseSlab_active lt
  have L : reverseClock s i - log 2 ≤ log a := by
    rw [show reverseClock s i - log 2 = reverseClock s (i+1) by
      unfold reverseClock; push_cast; ring]
    unfold a reverseLevel
    rw [log_exp]
    exact le_max_right ..
  have gap := abs_sub_le (reverseClock s i) (log a) (reverseClock s j)
  rw [abs_of_nonneg (sub_nonneg.mpr U)] at gap
  have step : sqrt 2 * exp (-|log a - reverseClock s j|/2) ≤
      2 * exp (-|reverseClock s i - reverseClock s j|/2) := by
    have e : exp (log 2/2) = sqrt 2 := by rw [exp_half,exp_log (by norm_num : (0:ℝ) < 2)]
    have E (x : ℝ) : 2 * exp x = exp (log 2 + x) := by rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
    rw [←e,←exp_add,E]
    exact exp_le_exp.mpr (by linarith only [L,gap])
  unfold reverseSlabHeight
  rw [mul_right_comm _ (blockHeight ..),mul_right_comm 2 (blockHeight ..)]
  exact mul_le_mul_of_nonneg_right step (blockHeight_nonneg ..)

theorem reverseSlab_profile (F : FBM.{0} (1/2)) (l s : ℝ) (i : ℕ) (t : ℝ) (w : F.Ω) :
    let a := reverseLevel l s (i+1)
    |(reverseSlab F l s i).X t w| ≤ sqrt 2 * blockHeight F a w * blockProfile (log a) t := by
  intro a
  change |clipBrownRead F a (reverseLevel l s i) t w| ≤ _
  by_cases lt : a < reverseLevel l s i
  · rw [clipBrownRead_lt F lt]
    exact clipped_slab_profile F (reverseLevel_pos ..) lt (reverseLevel_cap ..) t w
  rw [clipBrownRead_not_lt F lt,abs_zero]
  have p := blockHeight_nonneg F a w
  unfold blockProfile
  split <;> positivity

#print axioms reverseSlab_profile
end KiwiLean.R033
