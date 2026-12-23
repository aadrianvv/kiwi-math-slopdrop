import KiwiLean.R412.SearchTapeGrowthClockPaths
import KiwiLean.R412.SearchTapePageGameCost
import KiwiLean.R412.SearchTapeClockStageJoin
import KiwiLean.R412.SearchTapeProbeChooser

/-! Polynomial long-form bill of all nested signed clocks and the real inspector, on arbitrary candidate rows. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 240000
namespace KiwiLean.R412.BitWork.FeeBounds
open Bump.Exact
variable {α:Type} {s:α→ℕ}
theorem g_layerReadBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>layerReadBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add (Growth.add h3 (Growth.add (Growth.const 4) (Growth.mul (Growth.const 5) h2))) (Growth.const 3))) (Growth.add (Growth.add (Growth.add (g_metricBill h0 h3 h2) (g_metricBill h0 h3 h2)) (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (g_metricBill h0 h3 h2) (Growth.const 3))))) (Growth.const 3))) (Growth.const 3))

theorem g_oldLookup {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>oldLookup (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.const 1) (Growth.mul (Growth.mul h0 h0) (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 6))))

theorem g_layerFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>layerFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (Growth.add (g_layerReadBill h0 h1 h4 (Growth.add h5 (g_oldLookup h0 h5))) (Growth.add (Growth.const 1) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add (Growth.add (Growth.add h5 (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h3 (Growth.add (g_batchFee h0 h2 h4 h5 h5 h5) (Growth.const 3)))) (Growth.mul (Growth.add h3 (Growth.const 1)) (Growth.add h3 (Growth.const 2)))) (Growth.const 3))) (Growth.const 3)) (Growth.const 4)))))

theorem g_axisCount {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>axisCount (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.mul h1 (Growth.mul h2 (Growth.mul h0 (Growth.mul h2 h0)))) (Growth.const 2))

theorem g_allAxisFee {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>allAxisFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (g_extentCap (g_axisCount h0 h1 h2) (Growth.add (Growth.mul (Growth.const 3) h3) (Growth.const 2)) (Growth.add (Growth.add h4 (g_absGapFee h3 h4)) (Growth.const 2))) (Growth.mul (Growth.const 10) (Growth.pow (Growth.add (Growth.add (Growth.add (Growth.add (g_axisCount h0 h1 h2) h2) h0) h1) (Growth.const 1)) 2))) (Growth.const 3))

theorem g_patchWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>patchWidth (v0 a) (v1 a)) :=by
  exact (Growth.add (g_profileCap h0 h1) (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 1)))

theorem g_flagFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>flagFee (v0 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 3) h0) (Growth.const 6))

theorem g_wallBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>wallBill (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add h2 (Growth.const 3)))) (g_extentCap h0 h1 (Growth.add h2 (Growth.const 1)))) (g_cmpCap h1)) (Growth.const 6))

theorem g_fenceFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>fenceFee (v0 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 5) h0) (Growth.const 9))

theorem g_ownFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>ownFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add h2 (g_wallBill h0 h1 (g_fenceFee h2))) (Growth.const 3))

theorem g_markKernel {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>markKernel (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add h2 (g_flagFee h2)) (g_ownFee h0 h1 h2))

theorem g_uniformFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>uniformFee (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_flagFee h1) (Growth.const 3)))) (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 6)))) (Growth.const 3))))) (Growth.const 3))

theorem g_markBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>markBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (g_recCap h0 h2 (g_markKernel h0 h2 h3)) (Growth.const 3)))) (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (g_uniformFee h0 h3) (Growth.const 7))))) (Growth.const 3))

theorem g_patchBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>patchBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_markBill h0 h1 h2 h3) (g_wallBill h0 h2 (g_fenceFee h3))) (g_profileFee h1 h2)) (g_qUnit h2)) (g_wallBill h0 (Growth.add (Growth.mul (Growth.const 3) h2) (Growth.const 1)) (Growth.add h3 (Growth.const 2)))) (g_wallBill h0 (Growth.add (Growth.mul (Growth.const 3) h2) (Growth.const 1)) (Growth.add h3 (Growth.const 2)))) (g_cmpCap (g_patchWidth h1 h2))) (g_cmpCap (g_patchWidth h1 h2))) (Growth.const 9))

theorem g_storedColourFee {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>storedColourFee (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add h3 (Growth.const 3)))) (Growth.add (Growth.const 1) (Growth.mul (Growth.mul h2 h0) (Growth.add h3 (Growth.const 3))))) (Growth.const 3))

theorem g_splicedFee {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>splicedFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (g_tagBill (Growth.add h3 (Growth.const 1)) h3 h0 h2 h4) (g_storedColourFee h0 h1 h2 h4)) (g_oldLookup h0 h4)) (Growth.mul (Growth.const 2) h4)) (Growth.const 6))

theorem g_freshMetricFee {v0 v1 v2 v3 v4 v5 v6:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) :
    Growth s (fun a=>freshMetricFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a)) :=by
  exact (g_allAxisFee h0 h2 h3 (Growth.add h5 (g_patchWidth h1 h5)) (Growth.add (Growth.add h6 (g_oldLookup h0 h6)) (g_patchBill h0 h1 h5 (g_splicedFee h0 (Growth.add h2 (Growth.const 1)) h3 h4 h6))))

theorem g_freshWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>freshWidth (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 3) (Growth.add h1 (g_patchWidth h0 h1))) (Growth.const 2))

theorem g_writtenMetricFee {v0 v1 v2 v3 v4 v5 v6:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) :
    Growth s (fun a=>writtenMetricFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.pow h0 2) (Growth.add (Growth.add (g_freshMetricFee h0 h1 h2 h3 h4 h5 h6) (g_invBill (g_freshWidth h1 h5))) (Growth.const 8)))) (Growth.mul (Growth.const 3) (Growth.pow (Growth.add h0 (Growth.const 1)) 2))) (Growth.const 3))

theorem g_lastDrawFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>lastDrawFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h2 (Growth.add (g_batchFee h0 h1 (Growth.add (Growth.add h3 h5) (Growth.const 1)) h4 (g_oldLookup h0 h4) h4) (Growth.const 3)))) (Growth.mul (Growth.add h2 (Growth.const 1)) (Growth.add h2 (Growth.const 2)))) (Growth.const 3))

theorem g_conclusionFee {v0 v1 v2 v3 v4 v5 v6 v7 v8:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) (h8:Growth s v8) :
    Growth s (fun a=>conclusionFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a) (v8 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 3) h7) (g_writtenMetricFee h0 h1 h2 h3 h4 h6 h7)) (g_metricBill h0 (g_oldLookup h0 h7) (Growth.add h8 (Growth.const 1)))) h7) (g_lastDrawFee h0 h3 h5 h6 h7 h8)) (Growth.const 8))

theorem g_stageFee {v0 v1 v2 v3 v4 v5 v6 v7:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) :
    Growth s (fun a=>stageFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a)) :=by
  exact (Growth.add (Growth.add (g_layerFee h0 (Growth.mul h2 h0) h2 h4 h5 h6) (g_conclusionFee h0 h1 (Growth.mul h2 h0) h2 h3 h4 h5 h6 h7)) (Growth.const 6))

theorem g_playFee {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) (h8:Growth s v8) (h9:Growth s v9) (h10:Growth s v10) (h11:Growth s v11) :
    Growth s (fun a=>playFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a) (v8 a) (v9 a) (v10 a) (v11 a)) :=by
  have z_wm:=(g_metricBits h0 h3 h4 h5 h2 h8)
  have z_W:=(g_liveWidth h0 h7 h9 h10 z_wm)
  have z_K:=(g_liveFee h5 h0 h3 h4 h7 h9 h10 h11)
  exact (Growth.add (Growth.const 2) (Growth.mul (Growth.add h4 (Growth.const 1)) (Growth.add (g_stageFee h0 h1 h3 h4 h6 z_W z_K z_wm) (Growth.const 4))))

theorem g_clockCompare {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>clockCompare (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2)) (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add h2 (Growth.const 1))) (Growth.const 2)) (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 2)) h4) (Growth.const 3)) (Growth.const 3)) (Growth.const 3)) (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) h3) (Growth.mul (Growth.const 2) h1)) h4) (Growth.const 10))) (Growth.const 3))) (Growth.const 3))) (Growth.const 3))

theorem g_clockReadFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>clockReadFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_clockCompare h1 h2 h3 h4 h5) (Growth.const 3)))) (Growth.add (Growth.const 2) (Growth.mul (Growth.const 3) (Growth.add h2 (Growth.const 5))))) (Growth.const 3))

theorem g_sepWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>sepWidth (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (g_pathWidth h0 h1) h0) (Growth.const 5))

theorem g_flatProbeBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>flatProbeBill (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.add h1 (Growth.const 1)) (Growth.add h2 (Growth.const 3)))) (Growth.mul (Growth.const 2) (Growth.mul (Growth.add h1 (Growth.const 1)) h0))) (Growth.mul (Growth.const 4) (Growth.pow (Growth.add h1 (Growth.const 2)) 2))) (Growth.const 3))

theorem g_linkToll {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>linkToll (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add h1 (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add h1 h1) (Growth.const 6))))) (Growth.mul (Growth.const 3) (Growth.add h0 (Growth.const 1)))) (Growth.const 3))

theorem g_pathProbeBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>pathProbeBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.add (Growth.add h4 (g_wholePathBill h0 h1 (Growth.add h2 (Growth.const 1)) (g_linkToll h2 h4) h3)) (Growth.const 3))

theorem g_countCoordBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>countCoordBill (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2)) (Growth.const 3)))) h1) (Growth.mul (Growth.const 32) (Growth.pow (Growth.add h1 (Growth.const 2)) 2))) (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2))) (g_qUnit (Growth.add h1 (Growth.const 2)))) (Growth.const 5))

theorem g_sepBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>sepBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  have z_L:=(Growth.mul (Growth.add h2 (Growth.const 1)) h1)
  have z_w:=(g_sepWidth h3 z_L)
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add h4 h4) (g_flatProbeBill h1 h2 (g_pathProbeBill h0 h1 h2 h3 h4))) (g_onePathBill h0 h3 z_L)) (g_qUnit z_w)) (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2))) (g_compareFee (Growth.add (Growth.mul (Growth.const 3) z_w) (Growth.const 2)))) (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_countCoordBill h0 z_L) (Growth.const 3)))) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h0 (Growth.const 2)))) (Growth.const 3))) (Growth.const 9))

theorem g_inspectorRate {v0 v1 v2 v3 v4 v5 v6:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) :
    Growth s (fun a=>inspectorRate (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a)) :=by
  have z_step:=(g_stepBill h4 h3 h1 h2 h6 h6)
  have z_c:=(Growth.add (Growth.add (g_centerFee h3 z_step) h6) z_step)
  have z_p:=(g_sepBill h0 h1 h3 h5 z_c)
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.mul (Growth.add h3 (Growth.const 1)) (Growth.mul h1 h1)) (Growth.add (Growth.add (Growth.add z_step z_p) (Growth.const 3)) (Growth.const 3)))) (Growth.mul (Growth.mul (Growth.const 6) (Growth.add h3 (Growth.const 1))) (Growth.pow (Growth.add h1 (Growth.const 1)) 2))) (Growth.const 3))

#print axioms g_playFee
#print axioms g_inspectorRate
end KiwiLean.R412.BitWork.FeeBounds
