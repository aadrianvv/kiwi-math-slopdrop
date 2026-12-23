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
attribute [local irreducible] CellExpr.limits CellExpr.run CellExpr.mean
theorem maximum {a b:α→ℕ} (X:Growth s a) (Y:Growth s b):Growth s (fun i=>max (a i) (b i)) :=
  (X.add Y).mono (fun i=>by omega)
theorem decrease {a b:α→ℕ} (X:Growth s a):Growth s (fun i=>a i-b i):=
  X.mono (fun _=>Nat.sub_le ..)

theorem g_sumCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>sumCap (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.mul h0 (Growth.add h1 (Growth.const 1))) (Growth.add (Growth.add h0 h1) (Growth.const 1))) (Growth.const 1))

theorem g_noneWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>noneWidth (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 3) (Growth.add (g_sumCap h0 (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 2))) (Growth.const 1))) (Growth.const 1))

theorem g_netWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>netWidth (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 3) (Growth.add h1 (g_noneWidth h0 h1))) (Growth.const 2))

theorem g_trimCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>trimCap (v0 a) (v1 a)) :=by
  exact (g_sumCap h0 (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 2)))

theorem g_profileCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>profileCap (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 3) (Growth.add h1 (g_trimCap (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 1)) h1))) (Growth.const 1))

theorem g_cutsWidth {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>cutsWidth (v0 a)) :=by
  have U:=(CellExpr.growth Form.near h0 (Growth.const 2)).1
  have V:=(CellExpr.growth Form.far h0 (Growth.const 2)).1
  have W:=(CellExpr.growth Form.load h0 (Growth.const 2)).1
  exact maximum U (maximum V W)

theorem g_paintWidth {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>paintWidth (v0 a) (v1 a)) :=by
  exact (g_profileCap h0 (Growth.add h1 (g_cutsWidth h1)))

theorem g_faceWidth {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>faceWidth (v0 a) (v1 a) (v2 a)) :=by
  exact (g_netWidth (Growth.add h0 (Growth.const 1)) (Growth.add h2 (g_paintWidth h1 h2)))

theorem g_faceProbeFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>faceProbeFee (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add h1 (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 2))) (Growth.const 3))

theorem g_qUnit {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>qUnit (v0 a)) :=by
  exact (Growth.mul (Growth.const 40000) (Growth.pow (Growth.add h0 (Growth.const 2)) 3))

theorem g_cmpCap {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>cmpCap (v0 a)) :=by
  exact (Growth.add (Growth.add (g_qUnit h0) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) h0) (Growth.const 2)))) (Growth.const 9))

theorem g_extentCap {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>extentCap (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add h2 (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add h2 (Growth.const 3))))) (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_cmpCap h1) (Growth.const 3))))) (Growth.const 4))

theorem g_recCap {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>recCap (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add h2 (Growth.const 3)))) (g_extentCap h0 h1 h2)) (g_extentCap h0 h1 h2)) h2) (Growth.const 6))

theorem g_cutsFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>cutsFee (v0 a)) :=by
  have U:=(CellExpr.growth Form.near h0 (Growth.const 2)).2
  have V:=(CellExpr.growth Form.far h0 (Growth.const 2)).2
  have W:=(CellExpr.growth Form.load h0 (Growth.const 2)).2
  exact ((U.add V).add W).add (Growth.const 4)

theorem g_compareFee {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>compareFee (v0 a)) :=by
  exact (Growth.add (Growth.add (g_qUnit h0) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) h0) (Growth.const 2)))) (Growth.const 7))

theorem g_uniqueBill {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>uniqueBill (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (Growth.mul (Growth.const 2) (g_compareFee h1)) (Growth.const 6)))) (Growth.const 3))))

theorem g_meshCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>meshCap (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.const 4) h0)) (Growth.add (Growth.const 1) (Growth.mul (Growth.mul (Growth.const 2) h0) (Growth.add (Growth.mul (Growth.const 2) (g_compareFee h1)) (Growth.const 6))))) (g_uniqueBill (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 1)) h1)) (Growth.const 4))

theorem g_sumVisit {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>sumVisit (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add h2 (Growth.const 3)))) (Growth.add (Growth.const 2) (Growth.mul h0 (Growth.add (g_qUnit (g_sumCap h0 h1)) (Growth.const 3))))) (Growth.const 3))

theorem g_predCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>predCap (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_compareFee h1) (Growth.const 5)))) (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_cmpCap h1) (Growth.const 3))))) (Growth.const 3))

theorem g_keptFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>keptFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (g_sumVisit h0 h2 (Growth.add (Growth.mul (Growth.const 2) (g_compareFee h2)) (Growth.const 4))) (g_compareFee (g_sumCap h0 h2))) (g_predCap h1 h2)) (g_cmpCap h2)) (g_cmpCap h2)) (g_qUnit h2)) (Growth.const 8))

theorem g_trimFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>trimFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.const 2) h0)) (g_meshCap h0 h2)) (g_sumVisit h1 (Growth.add (Growth.mul (Growth.const 3) h2) (Growth.const 2)) (g_keptFee h0 h1 h2))) (Growth.const 3))

theorem g_profileFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>profileFee (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (g_trimFee h0 (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 1)) h1) (g_qUnit (Growth.add h1 (g_trimCap (Growth.add (Growth.mul (Growth.const 2) h0) (Growth.const 1)) h1)))) (Growth.const 3))

theorem g_paintCharge {v0 v1 v2 v3:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) :
    Growth s (fun a=>paintCharge (v0 a) (v1 a) (v2 a) (v3 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul h1 (Growth.add (g_recCap h0 h2 h3) (Growth.const 3)))) (g_cutsFee h2)) h3) (g_profileFee h1 (Growth.add h2 (g_cutsWidth h2)))) (Growth.const 5))

theorem g_selectionCap {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>selectionCap (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.add h0 (Growth.const 2)) (Growth.add h0 (Growth.const 3))) (Growth.mul (Growth.const 2) (Growth.add h0 (Growth.const 1)))) (Growth.add (Growth.const 1) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add h1 (Growth.const 3)))) (Growth.const 3))))) (Growth.add (Growth.const 1) (Growth.mul (Growth.add h0 (Growth.const 1)) (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.add h0 (Growth.const 2)) (Growth.add (Growth.add (Growth.mul (Growth.const 4) h0) (Growth.const 114)) (Growth.const 3)))) (Growth.const 3))))) (Growth.const 5))

theorem g_facePickFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>facePickFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add h2 h2) (g_faceProbeFee h0 h2)) (Growth.add (Growth.add (g_qUnit h1) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 2)))) (Growth.const 7))) (Growth.const 5))

theorem g_absGapFee {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>absGapFee (v0 a) (v1 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (Growth.add h1 h1) (g_qUnit h0)) (Growth.add (Growth.add (Growth.const 4) (Growth.mul (Growth.const 5) (Growth.add (Growth.mul (Growth.const 3) h0) (Growth.const 2)))) (Growth.const 2))) (Growth.const 5))

theorem g_invBill {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>invBill (v0 a)) :=by
  exact (Growth.add (Growth.mul (Growth.const 500) (Growth.pow (Growth.add h0 (Growth.const 2)) 3)) (Growth.const 3))

theorem g_quotCap {v0:α→ℕ} (h0:Growth s v0) :
    Growth s (fun a=>quotCap (v0 a)) :=by
  exact (Growth.add (Growth.add (g_invBill h0) (g_qUnit (Growth.add h0 (Growth.const 1)))) (Growth.const 3))

theorem g_noneFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>noneFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (g_sumVisit h0 (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 2)) (Growth.add (Growth.add (Growth.add h2 h2) (g_qUnit h1)) (Growth.const 5))) (g_quotCap (g_sumCap h0 (Growth.add (Growth.mul (Growth.const 3) h1) (Growth.const 2))))) (Growth.const 3))

theorem g_netFee {v0 v1 v2:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) :
    Growth s (fun a=>netFee (v0 a) (v1 a) (v2 a)) :=by
  exact (Growth.add (Growth.add (Growth.add (g_absGapFee (g_noneWidth h0 h1) (g_noneFee h0 h1 h2)) (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_absGapFee h1 h2) (Growth.const 3))))) (Growth.add (Growth.const 1) (Growth.mul h0 (Growth.add (g_cmpCap (g_netWidth h0 h1)) (Growth.const 3))))) (Growth.const 4))

theorem g_faceFee {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>faceFee (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  have z_p:=(g_faceProbeFee h3 h5)
  have z_cost:=(Growth.add (Growth.add (g_paintCharge h2 h1 h4 (Growth.add z_p h5)) h5) (Growth.const 2))
  have z_d:=(Growth.add h4 (g_paintWidth h1 h4))
  exact (Growth.add (Growth.add (Growth.add (Growth.add (g_selectionCap h0 (g_facePickFee h3 h4 h5)) h5) h5) (Growth.add (g_netFee (Growth.add h0 (Growth.const 1)) z_d z_cost) (Growth.add (Growth.add (g_noneFee (Growth.add h0 (Growth.const 1)) z_d z_cost) (g_qUnit (Growth.add z_d (g_noneWidth (Growth.add h0 (Growth.const 1)) z_d)))) (Growth.const 3)))) (Growth.const 6))

#print axioms g_faceWidth
#print axioms g_faceFee
end KiwiLean.R412.BitWork.FeeBounds
