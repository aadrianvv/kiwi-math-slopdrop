import KiwiLean.R412.SearchTapeGrowthLP
import KiwiLean.R412.SearchTapeAdaptiveFees

/-! Polynomial cost of the genuine finite optimizer and adaptive gate, separated from clock and page read joins. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP
variable {α:Type} {s:α→ℕ}
theorem g_correctBill {f0 f1 f2 f3 f4:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) :
    Growth s (fun a=>correctBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power) :=by
  have z_w:=(g_innerWidth h0 h1 h3 h4)
  have z_c:=(Growth.add (Growth.add (Growth.mul (Growth.const 3) (g_scalarWidth z_w h0)) (Growth.const 2)) z_w)
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_crossBill h0 (Growth.add z_w (Growth.const 1))) (g_oracleBill power h0 h1 h2 h3 z_w)) (g_gapBillPrime h0 z_w)) (Growth.add (Growth.add (g_qUnit z_c) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) z_c) (Growth.const 2)))) (Growth.const 7))) (g_moveBill h0 (Growth.add z_w (Growth.const 1)))) (Growth.const 7))

theorem g_restoreBill {f0 f1 f2 f3 f4:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) :
    Growth s (fun a=>restoreBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_recipBill (Growth.mul (Growth.const 8) (Growth.pow h4 2))) (g_targetBill h0 (g_shiftWidth h0 h1 h3 h4))) (g_recipBill (Growth.mul (Growth.const 256) (Growth.pow h4 2)))) (g_recipBill (Growth.mul (Growth.mul (Growth.const 4096) h0) (Growth.pow h4 2)))) (Growth.add (Growth.const 1) (Growth.mul (g_inner h0 h4) (Growth.add (g_correctBill power h0 h1 h2 h3 h4) (Growth.const 3))))) (Growth.mul (Growth.const 10) (Growth.pow (Growth.add (Growth.add (Growth.add h0 h4) (g_inner h0 h4)) (Growth.const 2)) 2))) (Growth.const 7))

theorem g_roundTickBill {f0 f1 f2 f3 f4 f6 f7:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) (h6:Growth s f6) (h7:Growth s f7) :
    Growth s (fun a=>roundTickBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power (f6 a) (f7 a)) :=by
  exact (Growth.add (Growth.add (Growth.add h6 h7) (g_restoreBill power h0 h1 h2 h3 h4)) (Growth.const 12))

theorem g_gateFee {f0 f1 f2 f3 f4 f6 f7:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) (h6:Growth s f6) (h7:Growth s f7) :
    Growth s (fun a=>gateFee (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power (f6 a) (f7 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (digitalCost_polynomial h0 h2 h1 h3 (Growth.add (Growth.mul (Growth.const 2) (Growth.add (Growth.add h1 h0) (Growth.const 1))) (Growth.const 5))) (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.const 1) (Growth.const 3)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3))) (g_oracleBill power h0 h1 h2 h3 (Growth.const 1))) (Growth.add (Growth.const 2) (Growth.mul (g_outer h0 h4) (Growth.add (g_roundTickBill power h0 h1 h2 h3 h4 h6 h7) (Growth.const 4))))) (Growth.const 7))

#print axioms g_gateFee
end KiwiLean.R412.BitWork.FeeBounds
