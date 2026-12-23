import KiwiLean.R412.SearchTapeGrowthLP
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
theorem g_correctBill {f0 f1 f2 f3 f4:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) :
    Growth s (fun a=>correctBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power) :=by
  dsimp only [correctBill]
  repeat' first | assumption | apply g_innerWidth | apply g_scalarWidth | apply g_crossBill | apply g_oracleBill | apply g_gapBillPrime | apply g_qUnit | apply g_moveBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_restoreBill {f0 f1 f2 f3 f4:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) :
    Growth s (fun a=>restoreBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power) :=by
  dsimp only [restoreBill]
  repeat' first | assumption | apply g_recipBill | apply g_targetBill | apply g_shiftWidth | apply g_inner | apply g_correctBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_roundTickBill {f0 f1 f2 f3 f4 f6 f7:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) (h6:Growth s f6) (h7:Growth s f7) :
    Growth s (fun a=>roundTickBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power (f6 a) (f7 a)) :=by
  dsimp only [roundTickBill]
  repeat' first | assumption | apply g_restoreBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_gateFee {f0 f1 f2 f3 f4 f6 f7:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) (h6:Growth s f6) (h7:Growth s f7) :
    Growth s (fun a=>gateFee (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power (f6 a) (f7 a)) :=by
  dsimp only [gateFee]
  repeat' first | assumption | apply digitalCost_polynomial | apply g_oracleBill | apply g_outer | apply g_roundTickBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_pageGameBill {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f13 f14:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) (h5:Growth s f5) (h6:Growth s f6) (h7:Growth s f7) (h8:Growth s f8) (h9:Growth s f9) (h10:Growth s f10) (h11:Growth s f11) (h13:Growth s f13) (h14:Growth s f14) :
    Growth s (fun a=>pageGameBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a) (f7 a) (f8 a) (f9 a) (f10 a) (f11 a) power (f13 a) (f14 a)) :=by
  dsimp only [pageGameBill]
  repeat' first | assumption | apply g_solutionBits | apply g_playFee | apply g_clockReadFee | apply g_outer | apply g_inspectorRate | apply g_tagRate | apply g_admitBill | apply g_gateFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_gateFee
#print axioms g_pageGameBill
end KiwiLean.R412.BitWork.FeeBounds
