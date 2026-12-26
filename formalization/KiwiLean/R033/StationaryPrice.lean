import KiwiLean.R033.SechShortRatio
import KiwiLean.R033.PhysicalTerminalRatio

/-! A change by two in the even degree has asymptotically no effect on the stationary reference. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



def stationaryPrice (G : PathLaw stationary) (k : ℕ) :=
  survival G.samples G.μ (log (terminalScale (2*k)) - log 2)

theorem stationaryPrice_pos (G : PathLaw stationary) (k : ℕ) : 0 < stationaryPrice G k :=
  sech_survival_pos G (sub_nonneg.mpr (log_le_log (by norm_num)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))))

theorem stationaryPrice_ratio (G : PathLaw stationary) :
    Tendsto (fun k : ℕ => stationaryPrice G k / stationaryPrice G (k+1)) atTop (𝓝 1) := by
  let a := fun k => terminalScale (2*k)
  let t := fun k => log (a k) - log 2
  have grow : Tendsto a atTop atTop := terminalScale_tendsto.comp
    (tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id)
  have late : Tendsto t atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [(tendsto_log_atTop.comp grow).eventually_ge_atTop (b+log 2)] with k hk
    exact le_sub_iff_add_le.mpr hk
  have ap (k) : 0 < a k := by unfold a terminalScale; positivity
  have inc (k) : a k ≤ a (k+1) := by
    unfold a terminalScale
    exact_mod_cast (show terminalCut (2*k)+2 ≤ terminalCut (2*(k+1))+2 by unfold terminalCut; omega)
  have tm (k) : t k ≤ t (k+1) :=
    by unfold t; linarith only [log_le_log (ap k) (inc k)]
  apply sech_short_ratio G late tm
  have lim : Tendsto (fun k => 2 / a k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  refine squeeze_zero (fun k => sub_nonneg.mpr (tm k)) ?_ lim
  intro k
  have bound : a (k+1) ≤ a k+2 := by
    unfold a terminalScale
    exact_mod_cast (show terminalCut (2*(k+1))+2 ≤ terminalCut (2*k)+2+2 by unfold terminalCut; omega)
  unfold t
  rw [sub_sub_sub_cancel_right,←log_div (ap _).ne' (ap _).ne']
  refine (log_le_sub_one_of_pos (div_pos (ap _) (ap _))).trans ?_
  rw [sub_le_iff_le_add,←div_self (ap k).ne',←add_div]
  exact div_le_div_of_nonneg_right (by linarith) (ap k).le

#print axioms stationaryPrice_ratio
end KiwiLean.R033
