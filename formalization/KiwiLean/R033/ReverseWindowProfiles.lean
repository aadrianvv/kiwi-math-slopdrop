import KiwiLean.R033.ReverseWindowHeight

/-! Compact containment, low-frequency decay and complementary
high-frequency decay are controlled by a single weighted height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverseSlab_inactive (F : FBM.{0} (1/2)) {l s : ℝ} {i : ℕ}
    (lt : ¬ reverseLevel l s (i+1) < reverseLevel l s i) (w : F.Ω) (t : ℝ) :
    (reverseSlab F l s i).path w t = 0 := by
  change clipBrownRead F _ _ t w = 0
  rw [clipBrownRead_not_lt F lt]

theorem reverseWindow_low (F : FBM.{0} (1/2)) (l s : ℝ) (K j : ℕ) (w : Fin K → F.Ω)
    (t : ℝ) (st : reverseClock s j ≤ t) :
    |reverseWindowHistory F l s K w j t| ≤
      reverseWindowHeight F l s K j w * exp (-(t-reverseClock s j)/2) := by
  rw [reverseWindowHistory,ContinuousMap.sum_apply,reverseWindowHeight,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  have hn := mul_nonneg (reverseSlabHeight_nonneg F l s i.val j (w i))
    (exp_pos (-(t-reverseClock s j)/2)).le
  by_cases h : j ≤ i.val
  · rw [ite_eq_left h]
    by_cases act : reverseLevel l s (i.val+1) < reverseLevel l s i.val
    · have lo := (reverseSlab_active act).trans ((reverseClock_strictAnti s).antitone h)
      refine (reverseSlab_profile F l s i.val t (w i)).trans ?_
      rw [low_block_cross lo st,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (reverseSlabHeight_bound F act j _) (exp_pos _).le
    · rw [reverseSlab_inactive F act,abs_zero]; exact hn
  · rw [ite_eq_right h,ContinuousMap.zero_apply,abs_zero]; exact hn

theorem reverseWindow_high (F : FBM.{0} (1/2)) (l s : ℝ) (K j : ℕ) (w : Fin K → F.Ω)
    (t : ℝ) (ts : t ≤ reverseClock s j) :
    |reverseWindowHistory F l s K w 0 t - reverseWindowHistory F l s K w j t| ≤
      reverseWindowHeight F l s K j w * exp (-2*(reverseClock s j-t)) := by
  simp only [reverseWindowHistory,ContinuousMap.sum_apply,Nat.zero_le,ite_true,
    ← Finset.sum_sub_distrib,reverseWindowHeight,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  have hn := mul_nonneg (reverseSlabHeight_nonneg F l s i.val j (w i))
    (exp_pos (-2*(reverseClock s j-t))).le
  by_cases h : j ≤ i.val
  · rw [ite_eq_left h,sub_self,abs_zero]; exact hn
  rw [ite_eq_right h,ContinuousMap.zero_apply,sub_zero]
  by_cases act : reverseLevel l s (i.val+1) < reverseLevel l s i.val
  · have hi : reverseClock s j ≤ log (reverseLevel l s (i.val+1)) := by
      rw [reverseLevel,log_exp]
      exact ((reverseClock_strictAnti s).antitone
        (show i.val+1 ≤ j from lt_of_not_ge h)).trans (le_max_right ..)
    refine (reverseSlab_profile F l s i.val t (w i)).trans ?_
    apply (mul_le_mul_of_nonneg_left (high_block_cross hi ts)
      (mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (reverseSlabHeight_bound F act j _) (exp_pos _).le
  · rw [reverseSlab_inactive F act,abs_zero]; exact hn

theorem reverseWindow_modulus (F : FBM.{0} (1/2)) (l s : ℝ) (K j : ℕ) (w : Fin K → F.Ω)
    (d x t : ℝ) (dx : d ≤ x) (dt : d ≤ t) :
    |reverseWindowHistory F l s K w j x - reverseWindowHistory F l s K w j t| ≤
      reverseWindowHeight F l s K j w * reverseMod (reverseClock s j) d * |x-t| := by
  simp only [reverseWindowHistory,ContinuousMap.sum_apply,← Finset.sum_sub_distrib,
    reverseWindowHeight,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  have hn := mul_nonneg (mul_nonneg (reverseSlabHeight_nonneg F l s i.val j (w i))
    (reverseMod_pos (reverseClock s j) d).le) (abs_nonneg (x-t))
  by_cases h : j ≤ i.val
  · rw [ite_eq_left h]
    by_cases act : reverseLevel l s (i.val+1) < reverseLevel l s i.val
    · have lo := (reverseSlab_active act).trans ((reverseClock_strictAnti s).antitone h)
      have H := reverse_pulse_modulus F (reverseLevel_pos ..) act (reverseLevel_cap ..)
        lo (reverseClock s j) dx dt (w i)
      rw [sub_self,add_zero,add_zero] at H
      change |clipBrownRead F _ _ x (w i) - clipBrownRead F _ _ t (w i)| ≤ _
      rw [clipBrownRead_lt F act]
      exact H.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (reverseSlabHeight_bound F act j _) (reverseMod_pos ..).le)
        (abs_nonneg _))
    · rw [reverseSlab_inactive F act,reverseSlab_inactive F act,sub_self,abs_zero]; exact hn
  · rw [ite_eq_right h,ContinuousMap.zero_apply,ContinuousMap.zero_apply,sub_self,abs_zero]; exact hn

theorem reverseWindow_compact (F : FBM.{0} (1/2)) (l s : ℝ) (K j : ℕ) (w : Fin K → F.Ω)
    {D : ℝ} (hd : reverseWindowHeight F l s K j w ≤ D) :
    reverseWindowHistory F l s K w j ∈ reversePathCompact (reverseClock s j) D := by
  refine ⟨?_,fun d x t dx dt => ?_⟩
  · have H := reverseWindow_low F l s K j w _ le_rfl
    rw [sub_self,neg_zero,zero_div,exp_zero,mul_one] at H
    exact H.trans hd
  · exact (reverseWindow_modulus F l s K j w d x t dx dt).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (reverseMod_pos ..).le)
        (abs_nonneg _))

#print axioms reverseWindow_compact
#print axioms reverseWindow_high
end KiwiLean.R033
