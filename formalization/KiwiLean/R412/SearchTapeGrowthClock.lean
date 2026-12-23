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
  dsimp only [layerReadBill]
  repeat' first | assumption | apply g_metricBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_oldLookup {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>oldLookup (v0 a) (v1 a)) :=by
  dsimp only [oldLookup]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_layerFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>layerFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [layerFee]
  repeat' first | assumption | apply g_layerReadBill | apply g_oldLookup | apply g_batchFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_axisCount {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>axisCount (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [axisCount]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_allAxisFee {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>allAxisFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [allAxisFee]
  repeat' first | assumption | apply g_extentCap | apply g_axisCount | apply g_absGapFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_patchWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>patchWidth (v0 a) (v1 a)) :=by
  dsimp only [patchWidth]
  repeat' first | assumption | apply g_profileCap | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_flagFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>flagFee (v0 a)) :=by
  dsimp only [flagFee]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_wallBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>wallBill (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [wallBill]
  repeat' first | assumption | apply g_extentCap | apply g_cmpCap | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_fenceFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>fenceFee (v0 a)) :=by
  dsimp only [fenceFee]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_ownFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>ownFee (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [ownFee]
  repeat' first | assumption | apply g_wallBill | apply g_fenceFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_markKernel {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>markKernel (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [markKernel]
  repeat' first | assumption | apply g_flagFee | apply g_ownFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_uniformFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>uniformFee (v0 a) (v1 a)) :=by
  dsimp only [uniformFee]
  repeat' first | assumption | apply g_flagFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_markBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>markBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  dsimp only [markBill]
  repeat' first | assumption | apply g_recCap | apply g_markKernel | apply g_uniformFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_patchBill {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>patchBill (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  dsimp only [patchBill]
  repeat' first | assumption | apply g_markBill | apply g_wallBill | apply g_fenceFee | apply g_profileFee | apply g_qUnit | apply g_cmpCap | apply g_patchWidth | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_storedColourFee {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>storedColourFee (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  dsimp only [storedColourFee]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_splicedFee {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>splicedFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [splicedFee]
  repeat' first | assumption | apply g_tagBill | apply g_storedColourFee | apply g_oldLookup | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_freshMetricFee {v0 v1 v2 v3 v4 v5 v6:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) :
    Growth s (fun a=>freshMetricFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a)) :=by
  dsimp only [freshMetricFee]
  repeat' first | assumption | apply g_allAxisFee | apply g_patchWidth | apply g_oldLookup | apply g_patchBill | apply g_splicedFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_freshWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>freshWidth (v0 a) (v1 a)) :=by
  dsimp only [freshWidth]
  repeat' first | assumption | apply g_patchWidth | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_writtenMetricFee {v0 v1 v2 v3 v4 v5 v6:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) :
    Growth s (fun a=>writtenMetricFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a)) :=by
  dsimp only [writtenMetricFee]
  repeat' first | assumption | apply g_freshMetricFee | apply g_invBill | apply g_freshWidth | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_lastDrawFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>lastDrawFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [lastDrawFee]
  repeat' first | assumption | apply g_batchFee | apply g_oldLookup | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_conclusionFee {v0 v1 v2 v3 v4 v5 v6 v7 v8:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) (h8:Growth s v8) :
    Growth s (fun a=>conclusionFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a) (v8 a)) :=by
  dsimp only [conclusionFee]
  repeat' first | assumption | apply g_writtenMetricFee | apply g_metricBill | apply g_oldLookup | apply g_lastDrawFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_stageFee {v0 v1 v2 v3 v4 v5 v6 v7:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) :
    Growth s (fun a=>stageFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a)) :=by
  dsimp only [stageFee]
  repeat' first | assumption | apply g_layerFee | apply g_conclusionFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_playFee {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) (h7:Growth s v7) (h8:Growth s v8) (h9:Growth s v9) (h10:Growth s v10) (h11:Growth s v11) :
    Growth s (fun a=>playFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a) (v7 a) (v8 a) (v9 a) (v10 a) (v11 a)) :=by
  dsimp only [playFee]
  repeat' first | assumption | apply g_metricBits | apply g_liveWidth | apply g_liveFee | apply g_stageFee | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_clockCompare {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>clockCompare (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [clockCompare]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_clockReadFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>clockReadFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [clockReadFee]
  repeat' first | assumption | apply g_clockCompare | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_sepWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>sepWidth (v0 a) (v1 a)) :=by
  dsimp only [sepWidth]
  repeat' first | assumption | apply g_pathWidth | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_flatProbeBill {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>flatProbeBill (v0 a) (v1 a) (v2 a)) :=by
  dsimp only [flatProbeBill]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_linkToll {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>linkToll (v0 a) (v1 a)) :=by
  dsimp only [linkToll]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_pathProbeBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>pathProbeBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [pathProbeBill]
  repeat' first | assumption | apply g_wholePathBill | apply g_linkToll | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_countCoordBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>countCoordBill (v0 a) (v1 a)) :=by
  dsimp only [countCoordBill]
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_sepBill {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>sepBill (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [sepBill]
  repeat' first | assumption | apply g_sepWidth | apply g_flatProbeBill | apply g_pathProbeBill | apply g_onePathBill | apply g_qUnit | apply g_compareFee | apply g_countCoordBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_inspectorRate {v0 v1 v2 v3 v4 v5 v6:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) (h6:Growth s v6) :
    Growth s (fun a=>inspectorRate (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a) (v6 a)) :=by
  dsimp only [inspectorRate]
  repeat' first | assumption | apply g_stepBill | apply g_centerFee | apply g_sepBill | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_playFee
#print axioms g_inspectorRate
end KiwiLean.R412.BitWork.FeeBounds
