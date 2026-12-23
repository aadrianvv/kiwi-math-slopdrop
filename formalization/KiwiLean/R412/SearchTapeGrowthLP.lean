import KiwiLean.R412.SearchTapeSolutionPowers
import KiwiLean.R412.SearchTapeRestoreBudget

/-! Degree-uniform bit costs for all genuine LP word locks, carry summaries, normalized signed gaps and lexical selectors. The optimizer exponent is fixed once, not allowed to vary with a page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP
variable {α:Type} {s:α→ℕ}
theorem g_diffBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Adaptive.ExactLP.diffBits (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add h0 h1) (Growth.add (Growth.add h0 h1) (Growth.const 1)))

theorem g_targetBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Adaptive.ExactLP.targetBits (f0 a) (f1 a)) :=by
  exact (g_diffBits (Growth.add h0 (Growth.const 1)) (Growth.add (Growth.add (Growth.mul (Growth.const 8) (Growth.pow h1 2)) h1) (Growth.add (Growth.mul (Growth.const 8) (Growth.pow h1 2)) h1)))

theorem g_directionBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Adaptive.ExactLP.directionBits (f0 a) (f1 a)) :=by
  exact (g_diffBits (Growth.add h0 (Growth.const 1)) (g_targetBits h0 h1))

theorem g_widthLP {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>Adaptive.ExactLP.width (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  exact (g_directionBits (g_solutionBits h0 h1 h2 h3) h3)

theorem g_shiftWidth {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>shiftWidth (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (g_solutionBits h0 h1 h2 h3) (Growth.const 2)) (Growth.add h3 (Growth.const 1))) (Growth.add (Growth.mul (Growth.const 8) (Growth.pow h3 2)) (Growth.const 2)))

theorem g_innerWidth {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>innerWidth (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_solutionBits h0 h1 h2 h3) (Growth.const 1)) (g_targetBits (g_solutionBits h0 h1 h2 h3) h3)) (g_widthLP h0 h1 h2 h3)) (g_vertexBits h0 h1 h2)) (Growth.const 1)) (Growth.add (Growth.mul (Growth.mul (Growth.const 4096) h0) (Growth.pow h3 2)) (Growth.const 2))) (Growth.add (Growth.mul (Growth.const 256) (Growth.pow h3 2)) (Growth.const 2))) (Growth.const 5))

theorem g_totalBits {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>Short.totalBits (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.mul h0 h1) (Growth.add h0 h1))

theorem g_scalarWidth {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>scalarWidth (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (g_totalBits (Growth.add (Growth.add h0 h0) (Growth.add h0 h0)) h1) h0) (Growth.const 1))

theorem g_dotCharge {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>dotCharge (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 4) h0) (Growth.const 9)))) (Growth.add (Growth.const 2) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 2) (g_qUnit h1)) (Growth.const 6))))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 4))

theorem g_gapBillPrime {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>gapBill' (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (Growth.mul (Growth.const 2) (g_dotCharge h0 (g_scalarWidth h1 h0))) (g_qUnit (g_scalarWidth h1 h0))) (Growth.const 3))

theorem g_chunkBill {f0:α→ℕ} (h0:Growth s f0) :
    Growth s (fun a=>chunkBill (f0 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_invBill h0) (Growth.mul (Growth.const 25) (Growth.add (Growth.mul (Growth.const 2) (Growth.add h0 (Growth.const 1))) (Growth.const 1)))) (Growth.add (Growth.const 1) (Growth.mul (Growth.const 20) (Growth.add h0 (Growth.const 3))))) (Growth.add (Growth.const 1) (Growth.mul (Growth.const 5) (Growth.add h0 (Growth.const 3))))) (Growth.mul (Growth.const 3) (Growth.add h0 (Growth.const 3)))) (Growth.const 6))

theorem g_sizeBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>sizeBill (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (g_chunkBill (Growth.add h1 (Growth.const 1)))) (Growth.const 7)))) (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.const 2) (Growth.mul h0 (Growth.add h1 (Growth.const 1))))) (Growth.mul (Growth.const 3) h0))) (Growth.mul h0 (Growth.add h1 (Growth.const 1)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 5))

theorem g_lockSize {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>lockSize (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add h0 h1) h2) (Growth.add h0 (Growth.const 1))) h3) (Growth.const 2))

theorem g_sweepBill {f0 f1 f2 f3:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>sweepBill (f0 a) (f1 a) (f2 a) (f3 a) power) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 8)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3)) (Growth.pow (g_lockSize h0 h1 h2 h3) power)) (Growth.const 5))

theorem g_selectBill {f0 f1 f2 f3:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>selectBill (f0 a) (f1 a) (f2 a) (f3 a) power) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.pow (g_lockSize h0 h1 h2 h3) power) (Growth.add (Growth.const 1) (Growth.mul h0 (g_sweepBill power h0 h1 h2 h3)))) (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 5)))) (Growth.const 3)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 5))

theorem g_oracleBill {f0 f1 f2 f3 f4:α→ℕ} (power:ℕ) (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) (h4:Growth s f4) :
    Growth s (fun a=>oracleBill (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) power) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (g_sizeBill h0 h4) (g_selectBill power h0 h1 h2 (Growth.add h3 (Growth.mul h0 (Growth.add h4 (Growth.const 1)))))) h3) (Growth.mul h0 (Growth.add h4 (Growth.const 1)))) (Growth.const 3))

theorem g_recipBill {f0:α→ℕ} (h0:Growth s f0) :
    Growth s (fun a=>recipBill (f0 a)) :=by
  exact (Growth.add (Growth.add (Growth.mul (Growth.const 32) (Growth.pow (Growth.add h0 (Growth.const 2)) 2)) (g_invBill (Growth.add h0 (Growth.const 1)))) (Growth.const 3))

theorem g_crossBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>crossBill (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.mul (Growth.const 4) h0) (g_qUnit h1)) (Growth.const 11)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3))

theorem g_targetBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>targetBill (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.add (g_crossBill h0 h1) (g_crossBill h0 (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 1)))) (Growth.const 3))

theorem g_moveBill {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>moveBill (f0 a) (f1 a)) :=by
  have z_u:=(Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 2))
  have z_v:=(Growth.add (Growth.mul (Growth.const 3) z_u) (Growth.const 1))
  exact (Growth.add (Growth.add (Growth.add (g_crossBill h0 h1) (g_crossBill h0 z_u)) (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.mul (Growth.const 4) h0) (g_qUnit z_v)) (Growth.const 10)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3))) (Growth.const 4))

#print axioms g_oracleBill
#print axioms g_innerWidth
end KiwiLean.R412.BitWork.FeeBounds
