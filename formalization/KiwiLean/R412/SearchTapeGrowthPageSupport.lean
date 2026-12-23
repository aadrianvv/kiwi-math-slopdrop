import KiwiLean.R412.SearchTapeGrowthFace
import KiwiLean.R412.SearchTapeNormBudget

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
  unfold lineCap;dsimp only
  repeat' first | assumption | apply g_invBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_deckCap {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>deckCap (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  unfold deckCap;dsimp only
  repeat' first | assumption | apply g_lineCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_admitBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>admitBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  unfold admitBill;dsimp only
  repeat' first | assumption | apply g_deckCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_deckCap
#print axioms g_admitBill
end KiwiLean.R412.BitWork.FeeBounds
