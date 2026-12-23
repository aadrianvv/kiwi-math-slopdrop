import KiwiLean.R412.SearchTapeFaceFees
import KiwiLean.R412.SearchTapeFormulaGrowth

/-! Closure of the actual bit-visit bills under polynomial growth.
Each lemma hides its expression before induction on the next composite
operation, avoiding repeated expansion of the arithmetic interpreter. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork.FeeBounds
variable {α:Type} {s:α→ℕ}
theorem maximum {a b:α→ℕ} (X:Growth s a) (Y:Growth s b):Growth s (fun i=>max (a i) (b i)) :=
  (X.add Y).mono (fun i=>by omega)
theorem decrease {a b:α→ℕ} (X:Growth s a):Growth s (fun i=>a i-b i):=
  X.mono (fun _=>Nat.sub_le ..)

theorem g_sumCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>sumCap (v0 a) (v1 a)) :=by
  unfold sumCap;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_noneWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>noneWidth (v0 a) (v1 a)) :=by
  unfold noneWidth;dsimp only
  repeat' first | assumption | apply g_sumCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_netWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>netWidth (v0 a) (v1 a)) :=by
  unfold netWidth;dsimp only
  repeat' first | assumption | apply g_noneWidth | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_trimCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>trimCap (v0 a) (v1 a)) :=by
  unfold trimCap;dsimp only
  repeat' first | assumption | apply g_sumCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_profileCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>profileCap (v0 a) (v1 a)) :=by
  unfold profileCap;dsimp only
  repeat' first | assumption | apply g_trimCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_cutsWidth {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>cutsWidth (v0 a)) :=by
  have U:=(CellExpr.growth Form.near h0 (Growth.const 2)).1
  have V:=(CellExpr.growth Form.far h0 (Growth.const 2)).1
  have W:=(CellExpr.growth Form.load h0 (Growth.const 2)).1
  exact maximum U (maximum V W)

theorem g_paintWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>paintWidth (v0 a) (v1 a)) :=by
  unfold paintWidth;dsimp only
  repeat' first | assumption | apply g_profileCap | apply g_cutsWidth | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_faceWidth {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>faceWidth (v0 a) (v1 a) (v2 a)) :=by
  unfold faceWidth;dsimp only
  repeat' first | assumption | apply g_netWidth | apply g_paintWidth | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_faceProbeFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>faceProbeFee (v0 a) (v1 a)) :=by
  unfold faceProbeFee;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_qUnit {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>qUnit (v0 a)) :=by
  unfold qUnit;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_cmpCap {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>cmpCap (v0 a)) :=by
  unfold cmpCap;dsimp only
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_extentCap {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>extentCap (v0 a) (v1 a) (v2 a)) :=by
  unfold extentCap;dsimp only
  repeat' first | assumption | apply g_cmpCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_recCap {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>recCap (v0 a) (v1 a) (v2 a)) :=by
  unfold recCap;dsimp only
  repeat' first | assumption | apply g_extentCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_cutsFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>cutsFee (v0 a)) :=by
  have U:=(CellExpr.growth Form.near h0 (Growth.const 2)).2
  have V:=(CellExpr.growth Form.far h0 (Growth.const 2)).2
  have W:=(CellExpr.growth Form.load h0 (Growth.const 2)).2
  exact ((U.add V).add W).add (Growth.const 4)

theorem g_compareFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>compareFee (v0 a)) :=by
  unfold compareFee;dsimp only
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_uniqueBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>uniqueBill (v0 a) (v1 a)) :=by
  unfold uniqueBill;dsimp only
  repeat' first | assumption | apply g_compareFee | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_meshCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>meshCap (v0 a) (v1 a)) :=by
  unfold meshCap;dsimp only
  repeat' first | assumption | apply g_compareFee | apply g_uniqueBill | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_sumVisit {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>sumVisit (v0 a) (v1 a) (v2 a)) :=by
  unfold sumVisit;dsimp only
  repeat' first | assumption | apply g_qUnit | apply g_sumCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_predCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>predCap (v0 a) (v1 a)) :=by
  unfold predCap;dsimp only
  repeat' first | assumption | apply g_compareFee | apply g_cmpCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_keptFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>keptFee (v0 a) (v1 a) (v2 a)) :=by
  unfold keptFee;dsimp only
  repeat' first | assumption | apply g_sumVisit | apply g_compareFee | apply g_sumCap | apply g_predCap | apply g_cmpCap | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_trimFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>trimFee (v0 a) (v1 a) (v2 a)) :=by
  unfold trimFee;dsimp only
  repeat' first | assumption | apply g_meshCap | apply g_sumVisit | apply g_keptFee | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_profileFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>profileFee (v0 a) (v1 a)) :=by
  unfold profileFee;dsimp only
  repeat' first | assumption | apply g_trimFee | apply g_qUnit | apply g_trimCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_paintCharge {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>paintCharge (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  unfold paintCharge;dsimp only
  repeat' first | assumption | apply g_recCap | apply g_cutsFee | apply g_profileFee | apply g_cutsWidth | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_selectionCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>selectionCap (v0 a) (v1 a)) :=by
  unfold selectionCap;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_facePickFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>facePickFee (v0 a) (v1 a) (v2 a)) :=by
  unfold facePickFee;dsimp only
  repeat' first | assumption | apply g_faceProbeFee | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_absGapFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>absGapFee (v0 a) (v1 a)) :=by
  unfold absGapFee;dsimp only
  repeat' first | assumption | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_invBill {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>invBill (v0 a)) :=by
  unfold invBill;dsimp only
  repeat' first | assumption | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_quotCap {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>quotCap (v0 a)) :=by
  unfold quotCap;dsimp only
  repeat' first | assumption | apply g_invBill | apply g_qUnit | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_noneFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>noneFee (v0 a) (v1 a) (v2 a)) :=by
  unfold noneFee;dsimp only
  repeat' first | assumption | apply g_sumVisit | apply g_qUnit | apply g_quotCap | apply g_sumCap | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_netFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>netFee (v0 a) (v1 a) (v2 a)) :=by
  unfold netFee;dsimp only
  repeat' first | assumption | apply g_absGapFee | apply g_noneWidth | apply g_noneFee | apply g_cmpCap | apply g_netWidth | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_faceFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>faceFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  unfold faceFee;dsimp only
  repeat' first | assumption | apply g_faceProbeFee | apply g_paintCharge | apply g_paintWidth | apply g_selectionCap | apply g_facePickFee | apply g_netFee | apply g_noneFee | apply g_qUnit | apply g_noneWidth | apply Growth.const | apply maximum | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_faceWidth
#print axioms g_faceFee
end KiwiLean.R412.BitWork.FeeBounds
