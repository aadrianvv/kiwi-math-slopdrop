import KiwiLean.R412.SearchTapeGrowthFace
import KiwiLean.R412.SearchTapePaintPages
import KiwiLean.R412.SearchTapeMetricGuard

/-! Closure of the actual bit-visit bills under polynomial growth.
Each lemma hides its expression before induction on the next composite
operation, avoiding repeated expansion of the arithmetic interpreter. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork.FeeBounds
variable {α:Type} {s:α→ℕ}
theorem g_shareWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>shareWidth (v0 a) (v1 a)) :=by
  unfold shareWidth;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_oneNameFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>oneNameFee (v0 a) (v1 a) (v2 a)) :=by
  unfold oneNameFee;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_oneReadFee {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>oneReadFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  unfold oneReadFee;dsimp only
  repeat' first | assumption | apply g_oneNameFee | apply g_compareFee | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_shareFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>shareFee (v0 a) (v1 a)) :=by
  unfold shareFee;dsimp only
  repeat' first | assumption | apply g_invBill | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_scoreBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>scoreBill (v0 a) (v1 a)) :=by
  unfold scoreBill;dsimp only
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_winnerCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>winnerCap (v0 a) (v1 a)) :=by
  unfold winnerCap;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_voteBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>voteBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  unfold voteBill;dsimp only
  repeat' first | assumption | apply g_scoreBill | apply g_winnerCap | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_loopBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>loopBill (v0 a) (v1 a)) :=by
  unfold loopBill;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_partitionBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>partitionBill (v0 a) (v1 a) (v2 a)) :=by
  unfold partitionBill;dsimp only
  repeat' first | assumption | apply g_loopBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_splitBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>splitBill (v0 a) (v1 a) (v2 a)) :=by
  unfold splitBill;dsimp only
  repeat' first | assumption | apply g_loopBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_batchFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>batchFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  unfold batchFee;dsimp only
  repeat' first | assumption | apply g_shareWidth | apply g_oneReadFee | apply g_shareFee | apply g_voteBill | apply g_partitionBill | apply g_splitBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_paintShelf {v0 v1 v2 v3 v4 v5 v6 v7:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) :
    Growth s (fun a=>paintShelf (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a)) :=by
  unfold paintShelf;dsimp only
  repeat' first | assumption | apply g_batchFee | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_mLoop {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>mLoop (v0 a) (v1 a)) :=by
  unfold mLoop;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_metricBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>metricBill (v0 a) (v1 a) (v2 a)) :=by
  unfold metricBill;dsimp only
  repeat' first | assumption | apply g_mLoop | apply g_compareFee | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_paintShelf
#print axioms g_metricBill
end KiwiLean.R412.BitWork.FeeBounds
