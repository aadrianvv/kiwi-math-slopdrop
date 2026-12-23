import KiwiLean.R412.SearchTapeGrowthPaint
import KiwiLean.R412.SearchTapeMetricSizePower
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

theorem g_pathWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>pathWidth (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.mul h1 h0) (Growth.add h1 h0)) (Growth.const 1))

theorem g_liveWidth {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>liveWidth (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add h2 (flowWidth h2 h3)) (g_pathWidth h1 h0)) h4) (Growth.const 1))

theorem g_tagRate {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>tagRate (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2)) h1) (Growth.const 3))

theorem g_onePathBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>onePathBill (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.const 2) (Growth.mul h2 (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (g_qUnit (g_pathWidth h1 h2))) (Growth.const 6))))

theorem g_pathsBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>pathsBill (v0 a) (v1 a) (v2 a)) :=by
  have z_w:=(g_pathWidth h1 h2)
  exact (Growth.add (Growth.add (g_onePathBill h0 h1 h2) (Growth.add (Growth.add (g_qUnit z_w) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) z_w) (Growth.const 2)))) (Growth.const 7))) (Growth.const 4))

theorem g_lineFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>lineFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add h3 (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (Growth.add h3 (Growth.mul (Growth.const 5) h2)) (Growth.const 5))))) h3) (Growth.add (Growth.add (g_onePathBill h0 h4 h5) (Growth.const 2)) (Growth.mul (Growth.mul h1 h2) (g_pathsBill h0 h4 h5)))) (Growth.const 6))

theorem g_bellmanFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>bellmanFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (Growth.add (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (Growth.add (g_lineFee h0 (maximum (Growth.const 1) h1) h2 h3 h4 h5) (Growth.const 2)) (Growth.const 3)))) (Growth.const 3))

theorem g_wholePathBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>wholePathBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 2) (Growth.mul (decrease h1) (g_bellmanFee h0 h1 h2 h3 h4 h1))) (g_lineFee h0 (maximum (Growth.const 1) h1) h2 h3 h4 h1)) (g_onePathBill h0 h4 h1)) (Growth.mul (Growth.const 2) h1)) (Growth.const 5))

theorem g_climbTick {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>climbTick (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2))) (Growth.mul (Growth.const 2) h1)) (Growth.const 6))

theorem g_centerFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>centerFee (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2)) (Growth.add (Growth.const 1) (Growth.mul h0 (g_climbTick h0 h1)))) h1) (Growth.const 4))

theorem g_tagBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>tagBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 5)))) (Growth.add (Growth.const 1) (Growth.mul (Growth.mul h3 h2) (Growth.add h4 (Growth.const 3))))) (Growth.const 3))

theorem g_padBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>padBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 5)))) (Growth.add (Growth.const 1) (Growth.mul h2 (Growth.add h3 (Growth.const 3))))) (Growth.const 3))

theorem g_stepBill {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>stepBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (g_tagBill h0 h1 h2 h3 h5) (g_padBill h0 h1 h2 h4)) h4) (Growth.const 6))

theorem g_clockCenterFee {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>clockCenterFee (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (g_centerFee h2 (g_stepBill (Growth.add h2 (Growth.const 1)) h2 h0 h1 h3 (g_tagRate h1 h3)))

theorem g_clockLinkFee {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>clockLinkFee (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add h3 (Growth.add (Growth.const 1) (Growth.mul h2 (Growth.add (Growth.add (g_clockCenterFee h0 h1 h2 h3) h3) (Growth.const 6))))) (Growth.mul (Growth.const 3) (Growth.add h2 (Growth.const 1)))) (Growth.const 3)) h3)

theorem g_clockPathFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>clockPathFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (g_wholePathBill h0 h1 (Growth.add h3 (Growth.const 1)) (g_clockLinkFee h1 h2 h3 h5) h4)

theorem g_liveFee {v0 v1 v2 v3 v4 v5 v6 v7:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) :
    Growth s (fun a=>liveFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add h6 (g_tagRate h2 h6)) (Growth.const 3)) (flowCash h5 h6)) (g_clockPathFee h0 h1 h2 h3 h4 h6)) h7) (Growth.const 3))

#print axioms g_clockPathFee
#print axioms g_liveFee
end KiwiLean.R412.BitWork.FeeBounds
