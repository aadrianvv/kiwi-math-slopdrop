import KiwiLean.R412.SearchTapeGrowthFace
import KiwiLean.R412.SearchTapeOutputFrame

/-! Closure of the actual bit-visit bills under polynomial growth.
Each lemma hides its expression before induction on the next composite
operation, avoiding repeated expansion of the arithmetic interpreter. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork.FeeBounds
variable {α:Type} {s:α→ℕ}
theorem g_arrayBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>arrayBill (v0 a) (v1 a)) :=by
  unfold arrayBill;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_nameBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>nameBill (v0 a) (v1 a)) :=by
  unfold nameBill;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_edgeBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>edgeBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  unfold edgeBill;dsimp only
  repeat' first | assumption | apply g_arrayBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_diskBill {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) (h8:Growth s v8) (h9:Growth s v9) :
    Growth s (fun a=>diskBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a) (v8 a) (v9 a)) :=by
  unfold diskBill;dsimp only
  repeat' first | assumption | apply g_arrayBill | apply g_nameBill | apply g_edgeBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_diskBill
end KiwiLean.R412.BitWork.FeeBounds
