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
  exact (Growth.add (Growth.mul (Growth.const 3) (Growth.add (Growth.add h1 (Growth.mul (Growth.const 8) h0)) (Growth.const 3))) (Growth.const 1))

theorem g_oneNameFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>oneNameFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.const 1) (Growth.mul (Growth.mul h1 h0) (Growth.add h2 (Growth.const 3))))

theorem g_oneReadFee {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>oneReadFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (g_oneNameFee h0 h1 h4)) h4) (Growth.const 3)) h3) (g_compareFee h2)) (Growth.const 3))

theorem g_shareFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>shareFee (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 8) h0) (Growth.mul (Growth.const 32) (Growth.pow (Growth.add (Growth.mul (Growth.const 8) h0) (Growth.const 2)) 2))) (g_invBill (Growth.add (Growth.mul (Growth.const 8) h0) (Growth.const 1)))) (g_qUnit (Growth.add (Growth.add h1 (Growth.mul (Growth.const 8) h0)) (Growth.const 3)))) (Growth.const 5))

theorem g_scoreBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>scoreBill (v0 a) (v1 a)) :=by
  have z_v:=(Growth.add (Growth.add h1 h0) (Growth.const 6))
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 32) (Growth.pow (Growth.add h0 (Growth.const 6)) 2)) (Growth.mul (Growth.const 9) (Growth.add h0 (Growth.const 6)))) (Growth.const 10)) (g_qUnit z_v)) (g_qUnit (Growth.add (Growth.mul (Growth.const 3) z_v) (Growth.const 1)))) (Growth.const 4))

theorem g_winnerCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>winnerCap (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 3) (Growth.add (Growth.mul (Growth.const 3) (Growth.add (Growth.add h1 h0) (Growth.const 6))) (Growth.const 1))) (Growth.const 2))

theorem g_voteBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>voteBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  have z_K:=(Growth.add (Growth.add (Growth.add h3 h4) (g_scoreBill h1 h2)) (Growth.const 3))
  have z_z:=(g_winnerCap h1 h2)
  exact (Growth.add (Growth.add (Growth.add z_K (Growth.const 2)) (Growth.mul h0 (Growth.add (Growth.add z_K (Growth.add (Growth.add (g_qUnit z_z) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) z_z) (Growth.const 2)))) (Growth.const 7))) (Growth.const 4)))) (Growth.const 2))

theorem g_loopBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>loopBill (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add h1 (Growth.const 3))))

theorem g_partitionBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>partitionBill (v0 a) (v1 a) (v2 a)) :=by
  have z_pad:=(g_loopBill h0 (Growth.add (Growth.mul (Growth.const 2) h2) (Growth.const 3)))
  have z_marks:=(g_loopBill h0 (g_loopBill h0 (Growth.add (Growth.mul (Growth.const 2) h2) (Growth.const 3))))
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_loopBill h1 (g_loopBill h0 z_pad)) (g_loopBill h0 (g_loopBill h1 z_pad))) (g_loopBill h1 (g_loopBill h0 (Growth.add (Growth.add z_marks (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 2))) (Growth.const 3))))) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h1 (Growth.const 2)))) h1) (Growth.const 8))

theorem g_splitBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>splitBill (v0 a) (v1 a) (v2 a)) :=by
  have z_nfee:=(Growth.add (Growth.add h2 (g_loopBill h0 h2)) (Growth.const 3))
  have z_pfee:=(Growth.add (Growth.add (g_loopBill h1 (g_loopBill h0 (Growth.add (Growth.mul (Growth.const 2) h2) (Growth.const 3)))) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h1 (Growth.const 2)))) (Growth.const 3))
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.mul h1 h0) (Growth.add z_nfee (Growth.const 5)))) (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add z_pfee (Growth.const 5))))) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h1 (Growth.const 2)))) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 5))

theorem g_batchFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>batchFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  have z_v:=(g_shareWidth h1 h2)
  have z_read:=(g_oneReadFee h0 h1 z_v h4 h5)
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_shareFee h1 h2) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h1 (Growth.const 2)))) (Growth.mul (Growth.mul (Growth.const 3) h1) h0)) (Growth.add (Growth.const 1) (Growth.mul (Growth.mul h1 h0) (Growth.add (g_voteBill h0 h1 z_v h3 h4) (Growth.const 5))))) (Growth.add (Growth.add (g_partitionBill h0 h1 z_read) (g_splitBill h0 h1 z_read)) (Growth.const 3))) (Growth.const 6))

theorem g_paintShelf {v0 v1 v2 v3 v4 v5 v6 v7:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) :
    Growth s (fun a=>paintShelf (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a)) :=by
  have z_v:=(maximum (Growth.add h1 (Growth.const 8)) h4)
  have z_rate:=(Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h3 (Growth.add (g_batchFee h0 h2 z_v h5 h6 h7) (Growth.const 3)))) (Growth.mul (Growth.add h3 (Growth.const 1)) (Growth.add h3 (Growth.const 2)))) (Growth.const 3)) (Growth.mul (Growth.const 2) (Growth.add h1 (Growth.const 4)))) (Growth.const 9))
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.add h1 (Growth.const 4)) (Growth.add z_rate (Growth.const 4)))) (Growth.mul (Growth.add h1 (Growth.const 5)) (Growth.add h1 (Growth.const 6)))) (Growth.const 3))

theorem g_mLoop {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>mLoop (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add h1 (Growth.const 3))))

theorem g_metricBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>metricBill (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (g_mLoop h0 (Growth.add (Growth.add h1 (Growth.mul (Growth.const 2) (g_compareFee h2))) (Growth.const 5))) (g_mLoop h0 (g_mLoop h0 (Growth.add (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.mul (Growth.const 2) (g_compareFee h2))) (Growth.const 6))))) (g_mLoop h0 (g_mLoop h0 (g_mLoop h0 (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 3) h1) (g_qUnit h2)) (g_compareFee (Growth.add (Growth.mul (Growth.const 3) h2) (Growth.const 2)))) (Growth.const 5)))))) (Growth.const 4))

#print axioms g_paintShelf
#print axioms g_metricBill
end KiwiLean.R412.BitWork.FeeBounds
