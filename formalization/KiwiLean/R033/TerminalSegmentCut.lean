import KiwiLean.R033.TerminalSegment

/-! A fixed finite initial block is entirely below every terminal
frequency bounded away from zero as the degree tends to infinity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem terminalEdge_low (h : ℕ) : terminalEdge h 0 = exp (terminalStart h 0) := by
  rw [terminalEdge,cutDyad_zero (show 2 ≤ (h:ℝ)+2 by simp),
    terminalStart,sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ)<2)]

theorem terminalEdge_high (h : ℕ) : terminalEdge h (prefixCover h) = exp 0 := by
  rw [terminalEdge,clip_endpoint_exact,terminalShift,sub_zero,exp_neg,
    exp_log (by positivity : 0 < (h:ℝ)+2),mul_inv_cancel₀ (by positivity),exp_zero]

theorem terminalEdge_small {h : ℕ → ℕ} (big : Tendsto h atTop atTop) (k : ℕ) :
    Tendsto (fun n => terminalEdge (h n) k) atTop (𝓝 0) := by
  have large : Tendsto (fun n => (h n : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      (tendsto_natCast_atTop_atTop.comp big)
  have lim := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_log_atTop.comp large))).const_mul (liteStart 2 k)
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [large.eventually_ge_atTop (liteStart 2 k)] with n hn
  simp only [terminalEdge,cutDyad,min_eq_right hn,terminalShift,sub_zero,Function.comp_apply]

theorem terminalSegment_split (F : FBM.{0} (1/2)) {h k : ℕ} (hk : k ≤ prefixCover h)
    (sg : Bool) (z : DyadicWorld F) :
    terminalSegment F h 0 k sg z + terminalSegment F h k (prefixCover h-k) sg z =
      physicalTerminalPath F h 0 sg z := by
  ext t
  let v : ℕ → ℝ := fun i =>
    (clippedDyadWindow F (by norm_num : (0:ℝ)<2) (by positivity : 0<(h:ℝ)+2) i).X
      (t+terminalShift h 0) (cutSign sg (z i).1)
  have cut := Finset.sum_range_add v k (prefixCover h-k)
  rw [Nat.add_sub_of_le hk,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range] at cut
  simp only [terminalSegment,ContinuousMap.add_apply,ContinuousMap.sum_apply]
  change (∑ i : Fin k, v (0+i.val)) + (∑ i : Fin (prefixCover h-k), v (k+i.val)) = _
  simp only [Nat.zero_add]
  refine cut.symm.trans ?_
  change (∑ i : Fin (prefixCover h), v i.val) =
    ∑ i : Fin (prefixCover h), ordinaryRefPulse F i.val ((h:ℝ)+2)
      (cutSign sg (z i.val).1) (t+terminalShift h 0)
  exact Finset.sum_congr rfl fun i _ => clipped_refPulse F i.isLt _ _

#print axioms terminalSegment_split
#print axioms terminalEdge_small
end KiwiLean.R033
