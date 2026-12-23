import KiwiLean.R412.SearchTapeGrowthOptimization
import KiwiLean.R412.SearchTapeGrowthClock
import KiwiLean.R412.SearchTapeGrowthPageSupport
import KiwiLean.R412.SearchTapePageGameCost

/-! Polynomial complete runtime of one adaptive calculation, including every numerically unsuccessful LP or bounded round. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP
variable {α:Type} {s:α→ℕ}
theorem g_pageGameBill {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f13 f14:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) (h5:Growth s f5) (h6:Growth s f6) (h7:Growth s f7) (h8:Growth s f8) (h9:Growth s f9) (h10:Growth s f10) (h11:Growth s f11) (h13:Growth s f13) (h14:Growth s f14) :
    Growth s (fun a=>pageGameBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a) (f7 a) (f8 a) (f9 a) (f10 a) (f11 a) power (f13 a) (f14 a)) :=by
  have z_s:=(Growth.add (g_solutionBits h2 h3 h6 h7) (Growth.const 1))
  have z_kr:=(g_playFee h0 h1 h1 h8 h9 h2 h10 z_s (Growth.add (Growth.add h13 z_s) (Growth.const 1)) h13 h14 (g_clockReadFee h11 (g_outer h2 h7) h8 h9 h10 h14))
  have z_ki:=(g_inspectorRate h2 h0 h8 h9 (Growth.add h9 (Growth.const 1)) z_s (Growth.add h14 (g_tagRate h8 h14)))
  exact (Growth.add (Growth.add (g_admitBill h2 h3 h4 h5) (g_gateFee power h2 h3 h3 h6 h7 z_kr z_ki)) (Growth.const 3))

#print axioms g_pageGameBill
end KiwiLean.R412.BitWork.FeeBounds
