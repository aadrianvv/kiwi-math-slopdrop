import KiwiLean.R033.PhysicalTerminalTest
import KiwiLean.R033.RightBudgetClock

/-! No subsequence of frequency scales is used. Even the small middle
word is absorbed by the true physical scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem terminalScale_tendsto : Tendsto terminalScale atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp evenQuarter_tendsto)

theorem terminalRatio_limit : Tendsto terminalRatio atTop (𝓝 2) := by
  have H : Tendsto (fun n => (3:ℝ) / terminalScale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop terminalScale_tendsto
  have gap (n : ℕ) : terminalRatio n - 2 = ((n%4 : ℕ):ℝ) / terminalScale n := by
    have e : (n:ℝ)+4 = ((n%4:ℕ):ℝ)+2*terminalScale n := by
      unfold terminalScale terminalCut
      exact_mod_cast (show n+4 = n%4+2*(2*(n/4)+2) by omega)
    have rp : 0 < terminalScale n := by unfold terminalScale; positivity
    rw [terminalRatio,e]
    field_simp
    ring
  have h : Tendsto (fun n => terminalRatio n - 2) atTop (𝓝 0) := by
    simp_rw [gap]
    apply squeeze_zero _ _ H
    · intro n
      unfold terminalScale
      positivity
    intro n
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show n%4 ≤ 3 by omega))
      (by unfold terminalScale; positivity)
  simpa only [sub_add_cancel,zero_add] using h.add_const 2

theorem symmetricFour_meas (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :
    MeasurableSet (symmetricFourEvent F h L η) := by
  have ne := nonempty_Icc.mpr (log_le_log (by norm_num : (0:ℝ)<2)
    (show 2 ≤ (h:ℝ)+2 by simp))
  have ma : MeasurableSet (symmetricPhysicalEvent F h L η) :=
    physical_signed_meas F h _ ne (by fun_prop) (by fun_prop)
  rw [symmetricFourEvent,physical_wall_ends]
  exact (ma.preimage (measurable_pi_apply (0 : Fin 3))).inter
    (ma.preimage (measurable_pi_apply (1 : Fin 3)))

#print axioms terminalRatio_limit
end KiwiLean.R033
