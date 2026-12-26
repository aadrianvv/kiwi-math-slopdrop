import KiwiLean.R033.SignedLaplaceBounds
import KiwiLean.R033.SignedLaplaceProjection
import KiwiLean.R033.ReverseWindowProfiles

/-! Continuation of arbitrary suffixes of a clipped reverse window.
The cost of a suffix uses the posterior estimate at its own cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverse_slab_norm (F : FBM (1/2)) {l : ℝ} {i j : ℕ} (ji : j ≤ i)
    (lt : reverseLevel l 0 (i+1) < reverseLevel l 0 i) (z : F.Ω) :
    ‖F.block (reverseLevel l 0 (i+1)) z‖ ≤ reverseSlabHeight F l 0 i j z := by
  let a := reverseLevel l 0 (i+1)
  have ap : 0 < a := reverseLevel_pos ..
  have lo : log a ≤ reverseClock 0 j :=
    (reverseSlab_active lt).trans ((reverseClock_strictAnti 0).antitone ji)
  have hi : reverseClock 0 j ≤ 0 := by
    have H := (reverseClock_strictAnti 0).antitone (Nat.zero_le j)
    simpa [reverseClock] using H
  have E : sqrt a ≤ exp (-|log a - reverseClock 0 j|/2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr lo),neg_neg,
      show sqrt a = exp (log a/2) by rw [exp_half,exp_log ap]]
    exact exp_le_exp.mpr (by linarith only [hi])
  have sq : 1 ≤ sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have B := blockHeight_nonneg F a z
  refine le_trans ?_ (reverseSlabHeight_bound F lt j z)
  calc
    _ = blockHeight F a z * sqrt a := by unfold blockHeight; field_simp; rfl
    _ ≤ sqrt 2 * blockHeight F a z * exp (-|log a - reverseClock 0 j|/2) :=
      mul_le_mul (le_mul_of_one_le_left B sq) E (sqrt_nonneg _) (by positivity)

theorem reverse_slab_laplace (F : FBM.{0} (1/2)) {l : ℝ} (lp : l ≤ 0) (i j : ℕ) (z : F.Ω) :
    ∃ f : ℝ → ℝ, LaplaceRep (reverseSlabHeight F l 0 i j z) f ∧
      ∀ t, (if j ≤ i then (reverseSlab F l 0 i).path z else 0) t =
        sqrt 2 * exp (-t/2) * f (exp (-t)) := by
  let a := reverseLevel l 0 (i+1)
  let b := reverseLevel l 0 i
  have zero : LaplaceRep (reverseSlabHeight F l 0 i j z) (fun _ => 0) := by
    have n : ‖(0 : LaplaceDual)‖ ≤ reverseSlabHeight F l 0 i j z :=
      ContinuousLinearMap.opNorm_zero.le.trans (reverseSlabHeight_nonneg ..)
    exact ⟨0,0,n,n,fun _ => by simp [laplaceRead]⟩
  by_cases ji : j ≤ i
  · rw [ite_eq_left ji]
    by_cases act : a < b
    · have ap : 0 < a := reverseLevel_pos ..
      have hi : reverseClock 0 i ≤ 0 := by
        have H := (reverseClock_strictAnti 0).antitone (Nat.zero_le i)
        simpa [reverseClock] using H
      have br : b ≤ 1 := exp_le_one_iff.mpr (max_le lp hi)
      have cap : b ≤ a+a := reverseLevel_cap ..
      let V := fun y => F.B (y-a) z
      have bound (y : ℝ) (hy : y ∈ Icc a b) : |V y| ≤ reverseSlabHeight F l 0 i j z := by
        have H := (F.block a z).norm_coe_le_norm (rescale a (y-a))
        rw [F.block_rescale ap (sub_nonneg.mpr hy.1) (by linarith only [hy.2,cap]),
          Real.norm_eq_abs] at H
        exact H.trans (reverse_slab_norm F ji act z)
      refine ⟨_,laplace_integral ap.le act.le br one_pos
        ((F.paths z).comp (continuous_id.sub continuous_const)) bound 0,?_⟩
      intro t
      change clipBrownRead F a b t z = _
      rw [clipBrownRead_lt F act,brownianPulse_physical F act]
      simpa only [log_one,add_zero,sqrt_one,div_one] using!
        primitiveOutput_terminal one_pos a b t 0 V
    exact ⟨_,zero,fun t => by rw [reverseSlab_inactive F act,mul_zero]⟩
  exact ⟨_,zero,fun t => by rw [ite_eq_right ji,ContinuousMap.zero_apply,mul_zero]⟩

#print axioms reverse_slab_laplace
end KiwiLean.R033
