import KiwiLean.R412.SearchTapeGrowthFace
import KiwiLean.R412.SearchTapeNormBudget
import KiwiLean.R412.SearchPrintedLPGate

/-! Closure of the actual bit-visit bills under polynomial growth.
Each lemma hides its expression before induction on the next composite
operation, avoiding repeated expansion of the arithmetic interpreter. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork.FeeBounds
variable {α:Type} {s:α→ℕ}
theorem g_lineCap {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>lineCap (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (g_invBill h2) (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 2)) (g_invBill h2)) (Growth.const 3)) (Growth.const 3)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3))) (Growth.const 3))

theorem g_deckCap {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>deckCap (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 2)) (g_lineCap h0 h2 h3)) (Growth.const 3)) (Growth.const 3)))) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h1 (Growth.const 2)))) (Growth.const 3))

theorem g_admitBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>admitBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (g_deckCap h0 h1 h2 h3) (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (Growth.const 3) (Growth.const 3))))) (Growth.const 3))

#print axioms g_deckCap
#print axioms g_admitBill
end KiwiLean.R412.BitWork.FeeBounds
