import KiwiLean.R033.ReverseWindowLaw
import KiwiLean.R033.PhysicalPairReference
import KiwiLean.R033.WindowChainBridge

/-! Translate the entire physical readout to a fixed terminal log
clock. The lower edge retains the exact dependence on h. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalShift (h : ℕ) (s : ℝ) := log ((h:ℝ)+2) - s

def terminalStart (h : ℕ) (s : ℝ) := log 2 - terminalShift h s

def physicalTerminalPath (F : FBM.{0} (1/2)) (h : ℕ) (s : ℝ) (sg : Bool)
    (z : DyadicWorld F) : C(ℝ,ℝ) where
  toFun t := ∑ i : Fin (prefixCover h), ordinaryRefPulse F i.val ((h:ℝ)+2)
    (cutSign sg (z i.val).1) (t + terminalShift h s)
  continuous_toFun := by
    apply continuous_finsetSum
    intro i _
    simp only [← clipped_refPulse F i.isLt]
    exact (PathLaw.cont _ _).comp (continuous_id.add continuous_const)

theorem terminalStart_wide {h : ℕ} (h2 : 2 ≤ h) (s : ℝ) :
    terminalStart h s ≤ reverseClock s 1 := by
  have H := log_le_log (by norm_num : (0:ℝ) < 2*2)
    (by exact_mod_cast (show 2*2 ≤ h+2 by omega) : (2:ℝ)*2 ≤ (h:ℝ)+2)
  rw [log_mul (by norm_num) (by norm_num)] at H
  unfold terminalStart terminalShift reverseClock
  push_cast
  linarith only [H]

theorem terminalStart_cover (h : ℕ) (s : ℝ) :
    reverseClock s (prefixCover h) ≤ terminalStart h s := by
  have H : log ((h:ℝ)+2) ≤ cutClock (prefixCover h) := by
    apply log_le_log (by positivity)
    rw [actualStart_eq]
    exact add_le_add (by exact_mod_cast prefixCover_large h) le_rfl
  rw [cutClock_embedding] at H
  unfold terminalStart terminalShift reverseClock
  linarith only [H]

theorem terminalStart_small {h : ℕ → ℕ} (big : Tendsto h atTop atTop) (s : ℝ) :
    Tendsto (fun n => terminalStart (h n) s) atTop atBot := by
  have ht := tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2:ℝ) (tendsto_natCast_atTop_atTop.comp big))
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [ht.eventually_ge_atTop (log 2 + s - b)] with n hn
  change _ ≤ log ((h n:ℝ)+2) at hn
  unfold terminalStart terminalShift
  linarith only [hn]

def PathLaw.translatedWindow {h : ℕ} (Q : PathLaw (windowKernel 2 ((h:ℝ)+2))) (s : ℝ) :
    PathLaw (windowKernel (exp (terminalStart h s)) (exp s)) where
  Ω := Q.Ω
  μ := Q.μ
  X := fun t => Q.X (t+terminalShift h s)
  meas := fun _ => Q.meas _
  cont := fun w => (Q.cont w).comp (continuous_id.add continuous_const)
  gaussian := Q.gaussian.comp_right (fun t => t+terminalShift h s)
  mean := fun _ => Q.mean _
  covar := by
    intro t u
    have low : 2 * exp (-terminalShift h s) = exp (terminalStart h s) := by
      rw [terminalStart,sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
    have high : ((h:ℝ)+2) * exp (-terminalShift h s) = exp s := by
      rw [←exp_log (by positivity : 0 < (h:ℝ)+2),← exp_add]
      congr 1
      unfold terminalShift
      ring
    rw [Q.covar,translated_windowKernel,low,high]

#print axioms PathLaw.translatedWindow
end KiwiLean.R033
