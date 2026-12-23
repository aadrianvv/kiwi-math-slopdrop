import KiwiLean.R412.SearchTapeSignalGrowth
import KiwiLean.R412.SearchTapeReportNumbers
import KiwiLean.R412.SearchTapeFacePower

/-! Composition of the paid common-direction board, full report write,
score access and saved metric access. All expressions are uniform in
array lengths, operand widths and concrete probe times. -/
set_option autoImplicit false
set_option maxHeartbeats 270000
namespace KiwiLean.R412.BitWork.FeeBounds
open Routing.Diagram.Search.BoardMeter
variable {T:Type} {s:T→ℕ} {a b d p u v:T→QueryCap} {n m k e l w r:T→ℕ}
theorem growsDir (A:QueryCap.Grows s a) (D:QueryCap.Grows s d) (P:QueryCap.Grows s p) (R:Growth s r):
    QueryCap.Grows s (fun i=>dirCap (a i) (d i) (p i) (r i)):=by
  let c:=fun t:ℕ=>@Growth.const T s t
  let rad:=QueryCap.Grows.toll R (ReportPrice.rad_growth A A D)
  let W:=rad.1;let K:=rad.2
  have E:Growth s (fun i=>absGapFee ((QueryCap.toll (r i) (ReportPrice.rad (a i) (a i) (d i))).width)
    ((QueryCap.toll (r i) (ReportPrice.rad (a i) (a i) (d i))).fee)):=
    ((((K.add K).add (g_qUnit W)).add (((c 4).add ((c 5).mul (((c 3).mul W).add (c 2)))).add (c 2))).add (c 5))
  exact ⟨((((c 3).mul W).add (c 2)).add P.1),E.add P.2⟩
theorem growsJoint (N:Growth s n) (K:Growth s k) (E:Growth s e) (R:Growth s r)
    (D:QueryCap.Grows s d) (B:QueryCap.Grows s b) (A:QueryCap.Grows s a):
    QueryCap.Grows s (fun i=>jointCap (n i) (k i) (e i) (r i) (d i) (b i) (a i)):=by
  let c:=fun t:ℕ=>@Growth.const T s t
  let W:=(D.1.add B.1).add A.1;let T':=(D.2.add B.2).add A.2
  have sz:=(arithmetic_growth _ _ _ E W T').1
  have bill:=(board_cost_polynomial _ _ _ _ _ (N.add (c 2)) E R W T').2.2
  have dir:Growth s (fun i=>emitDirectionFee (n i) (k i)):=
    let v:=((c 8).mul ((N.add (c 2)).pow 2)).mul (K.add (c 1))
    let t:=(((c 4).mul (N.add (c 1))).add (c 1)).mul (K.add (c 1))
    (v.add t).add (c 4)
  exact ⟨sz,(dir.add bill).add (c 3)⟩
theorem growsMetricWrite (N:Growth s n) (A:QueryCap.Grows s a):Growth s (fun i=>metricWriteFee (n i) (a i)):=by
  let c:=fun t:ℕ=>@Growth.const T s t
  let inv:=((c 500).mul ((A.1.add (c 2)).pow 3)).add (c 3)
  exact (((c 1).add ((N.pow 2).mul ((A.2.add inv).add (c 8)))).add ((c 3).mul ((N.add (c 1)).pow 2))).add (c 3)
theorem growsPost (N:Growth s n) (E:Growth s e) (L:Growth s l) (M:Growth s m) {deg:T→ℕ} (H:Growth s deg)
    (J:QueryCap.Grows s u) (Raw:QueryCap.Grows s a) (D:QueryCap.Grows s d) (Del:QueryCap.Grows s v)
    (P:QueryCap.Grows s p) (B:QueryCap.Grows s b) (R:Growth s r) (K:Growth s k):
    Growth s (fun i=>postBill (n i) (e i) (deg i) (m i) (l i) (u i) (a i) (d i) (v i) (p i) (b i) (r i) (k i)):=by
  have Q:=ReportPrice.score_growth H M R Raw D Del P
  exact ((growsMetricWrite N J).add (ReportPrice.bank_fee_growth E N L M Q B R K)).add (Growth.const 4)
#print axioms growsDir
#print axioms growsJoint
#print axioms growsPost
end KiwiLean.R412.BitWork.FeeBounds
