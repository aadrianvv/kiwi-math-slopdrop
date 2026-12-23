import KiwiLean.R412.SearchTapeGrowthFace
import KiwiLean.R412.SearchTapeCorrectCost

/-! Degree-uniform bit costs for all genuine LP word locks, carry summaries, normalized signed gaps and lexical selectors. The optimizer exponent is fixed once, not allowed to vary with a page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP
variable {α:Type} {s:α→ℕ}
theorem g_vertexBits {f0 f1 f2:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) :
    Growth s (fun a=>vertexBits (f0 a) (f1 a) (f2 a)) :=by
  dsimp only [vertexBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_denominator {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>denominator (f0 a) (f1 a)) :=by
  dsimp only [denominator]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_outer {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>outer (f0 a) (f1 a)) :=by
  dsimp only [outer]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_inner {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>inner (f0 a) (f1 a)) :=by
  dsimp only [inner]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_solutionBits {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>solutionBits (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  dsimp only [solutionBits]
  repeat' first | assumption | apply g_vertexBits | apply g_denominator | apply g_outer | apply g_inner | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_diffBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Adaptive.ExactLP.diffBits (f0 a) (f1 a)) :=by
  dsimp only [Adaptive.ExactLP.diffBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_targetBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Adaptive.ExactLP.targetBits (f0 a) (f1 a)) :=by
  dsimp only [Adaptive.ExactLP.targetBits]
  repeat' first | assumption | apply g_diffBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_directionBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Adaptive.ExactLP.directionBits (f0 a) (f1 a)) :=by
  dsimp only [Adaptive.ExactLP.directionBits]
  repeat' first | assumption | apply g_diffBits | apply g_targetBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_widthLP {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>Adaptive.ExactLP.width (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  dsimp only [Adaptive.ExactLP.width]
  repeat' first | assumption | apply g_directionBits | apply g_solutionBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_shiftWidth {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>shiftWidth (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  dsimp only [shiftWidth]
  repeat' first | assumption | apply g_solutionBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_innerWidth {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>innerWidth (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  dsimp only [innerWidth]
  repeat' first | assumption | apply g_solutionBits | apply g_targetBits | apply g_widthLP | apply g_vertexBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_totalBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Short.totalBits (f0 a) (f1 a)) :=by
  dsimp only [Short.totalBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_scalarWidth {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>scalarWidth (f0 a) (f1 a)) :=by
  dsimp only [scalarWidth]
  repeat' first | assumption | apply g_totalBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_dotCharge {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>dotCharge (f0 a) (f1 a)) :=by
  dsimp only [dotCharge]
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_gapBillPrime {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>gapBill' (f0 a) (f1 a)) :=by
  dsimp only [gapBill']
  repeat' first | assumption | apply g_dotCharge | apply g_scalarWidth | apply g_qUnit | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_chunkBill {f0:α→ℕ} (h0:Growth s f0) :
    Growth s (fun a=>chunkBill (f0 a)) :=by
  dsimp only [chunkBill]
  repeat' first | assumption | apply g_invBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_sizeBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>sizeBill (f0 a) (f1 a)) :=by
  dsimp only [sizeBill]
  repeat' first | assumption | apply g_chunkBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_lockSize {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>lockSize (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  dsimp only [lockSize]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_sweepBill {f0 f1 f2 f3:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>sweepBill (f0 a) (f1 a) (f2 a) (f3 a) power) :=by
  dsimp only [sweepBill]
  repeat' first | assumption | apply g_lockSize | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_selectBill {f0 f1 f2 f3:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>selectBill (f0 a) (f1 a) (f2 a) (f3 a) power) :=by
  dsimp only [selectBill]
  repeat' first | assumption | apply g_lockSize | apply g_sweepBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_oracleBill {f0 f1 f2 f3 f4:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) :
    Growth s (fun a=>oracleBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power) :=by
  dsimp only [oracleBill]
  repeat' first | assumption | apply g_sizeBill | apply g_selectBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_recipBill {f0:α→ℕ} (h0:Growth s f0) :
    Growth s (fun a=>recipBill (f0 a)) :=by
  dsimp only [recipBill]
  repeat' first | assumption | apply g_invBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_crossBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>crossBill (f0 a) (f1 a)) :=by
  dsimp only [crossBill]
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_targetBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>targetBill (f0 a) (f1 a)) :=by
  dsimp only [targetBill]
  repeat' first | assumption | apply g_crossBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_moveBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>moveBill (f0 a) (f1 a)) :=by
  dsimp only [moveBill]
  repeat' first | assumption | apply g_crossBill | apply g_qUnit | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_oracleBill
#print axioms g_innerWidth
end KiwiLean.R412.BitWork.FeeBounds
