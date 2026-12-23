import KiwiLean.R412.SearchTapeGrowthPaint
import KiwiLean.R412.SearchTapeClockRates

/-! A single polynomial covers each actually paid primitive used by the dynamic clock path and all six clock-expression trees. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 240000
namespace KiwiLean.R412.BitWork.FeeBounds
open Bump.Exact
variable {α:Type} {s:α→ℕ}
theorem flowWidth {w k:α→ℕ} (W:Growth s w) (K:Growth s k):Growth s (fun a=>flowSum (w a) (k a) Prod.fst):=by
  let P:=fun j=>(CellExpr.growth (Form.clockFlow j) W K).1
  exact ((((((P .alpha).add (P .width)).add (P .small)).add (P .theta)).add (P .cap)).add (P .inner)).add (Growth.const 1)

theorem flowCash {w k:α→ℕ} (W:Growth s w) (K:Growth s k):Growth s (fun a=>flowSum (w a) (k a) Prod.snd):=by
  let P:=fun j=>(CellExpr.growth (Form.clockFlow j) W K).2
  exact ((((((P .alpha).add (P .width)).add (P .small)).add (P .theta)).add (P .cap)).add (P .inner)).add (Growth.const 1)

theorem g_radixBits {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>Kit.radixBits (v0 a) (v1 a)) :=by
  dsimp only [Kit.radixBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_denomBits {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>Kit.denomBits (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [Kit.denomBits]
  repeat' first | assumption | apply g_radixBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_reachBits {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>reachBits (v0 a) (v1 a)) :=by
  dsimp only [reachBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_metricBits {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>Kit.metricBits (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [Kit.metricBits]
  repeat' first | assumption | apply g_denomBits | apply g_reachBits | apply g_radixBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_pathWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>pathWidth (v0 a) (v1 a)) :=by
  dsimp only [pathWidth]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_liveWidth {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>liveWidth (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [liveWidth]
  repeat' first | assumption | apply flowWidth | apply g_pathWidth | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_tagRate {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>tagRate (v0 a) (v1 a)) :=by
  dsimp only [tagRate]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_onePathBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>onePathBill (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [onePathBill]
  repeat' first | assumption | apply g_qUnit | apply g_pathWidth | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_pathsBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>pathsBill (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [pathsBill]
  repeat' first | assumption | apply g_pathWidth | apply g_onePathBill | apply g_qUnit | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_lineFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>lineFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [lineFee]
  repeat' first | assumption | apply g_onePathBill | apply g_pathsBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_bellmanFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>bellmanFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [bellmanFee]
  repeat' first | assumption | apply g_lineFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_wholePathBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>wholePathBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [wholePathBill]
  repeat' first | assumption | apply g_bellmanFee | apply g_lineFee | apply g_onePathBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_climbTick {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>climbTick (v0 a) (v1 a)) :=by
  dsimp only [climbTick]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_centerFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>centerFee (v0 a) (v1 a)) :=by
  dsimp only [centerFee]
  repeat' first | assumption | apply g_climbTick | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_tagBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>tagBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [tagBill]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_padBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>padBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  dsimp only [padBill]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_stepBill {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>stepBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [stepBill]
  repeat' first | assumption | apply g_tagBill | apply g_padBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_clockCenterFee {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>clockCenterFee (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  dsimp only [clockCenterFee]
  repeat' first | assumption | apply g_centerFee | apply g_stepBill | apply g_tagRate | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_clockLinkFee {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>clockLinkFee (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  dsimp only [clockLinkFee]
  repeat' first | assumption | apply g_clockCenterFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_clockPathFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>clockPathFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [clockPathFee]
  repeat' first | assumption | apply g_wholePathBill | apply g_clockLinkFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_liveFee {v0 v1 v2 v3 v4 v5 v6 v7:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) :
    Growth s (fun a=>liveFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a)) :=by
  dsimp only [liveFee]
  repeat' first | assumption | apply flowCash | apply g_tagRate | apply g_clockPathFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_clockPathFee
#print axioms g_liveFee
end KiwiLean.R412.BitWork.FeeBounds
