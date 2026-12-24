import KiwiLean.R412.SearchTapeSignalBankCost
import KiwiLean.R412.SearchTapeGrowthFace
/-! Width and bit-tick closure for the actual printed score/arc length,
amplitude, all-edge peak and final expansion ceiling at arbitrary input
sizes. Bounds depend on the syntax and lengths, never on a real value. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace KiwiLean.R412.BitWork.ReportPrice
open FeeBounds
variable {T:Type} {s:T→ℕ} {a b d p:T→QueryCap} {n l m e k w:T→ℕ}

theorem rad_growth (A:QueryCap.Grows s a) (B:QueryCap.Grows s b) (D:QueryCap.Grows s d):
    QueryCap.Grows s (fun i=>rad (a i) (b i) (d i)):=by
  let c:=fun t:ℕ=>@QueryCap.Grows.fixed T s (QueryCap.literal t)
  exact ((c 0).op ((A.op D).op (c 10))).op ((c 0).op ((B.op D).op (c 20)))
theorem lip_growth (L:Growth s l) (M:Growth s m):
    QueryCap.Grows s (fun i=>lip (l i) (m i)):=
  ((QueryCap.Grows.natIn L).op (QueryCap.Grows.fixed (QueryCap.literal 4))).op (QueryCap.Grows.natIn M)
theorem amp_growth (B:QueryCap.Grows s b) (L:Growth s l) (M:Growth s m):
    QueryCap.Grows s (fun i=>amp (b i) (l i) (m i)):=
  ((QueryCap.Grows.fixed (QueryCap.literal 1000)).op (B.op B)).op (lip_growth L M)
theorem long_growth (B:QueryCap.Grows s b) (A:QueryCap.Grows s a)
    (P:QueryCap.Grows s p) (D:QueryCap.Grows s d) (N:Growth s n):
    QueryCap.Grows s (fun i=>long (b i) (a i) (p i) (d i) (n i)):=by
  let c:=fun t:ℕ=>@QueryCap.Grows.fixed T s (QueryCap.literal t)
  exact ((c 100).op B).op ((c 1).op ((A.op P).op (D.op (QueryCap.Grows.natIn N))))
theorem stored_score_fee_growth (E:Growth s e) (N:Growth s n) (K:Growth s k):
    Growth s (fun i=>bankScoreFee (e i) (n i) (k i)) ∧ Growth s (fun i=>bankLengthFee (e i) (k i)):=by
  let c:=fun t:ℕ=>@Growth.const T s t
  exact ⟨(c 1).add ((E.mul N).mul ((K.add K).add (c 6))),(c 1).add (E.mul (K.add (c 3)))⟩
theorem peak_growth (E:Growth s e) (K:Growth s k) (W:Growth s w):
    QueryCap.Grows s (fun i=>peakRead (e i) (k i) (w i)):=by
  let c:=fun t:ℕ=>@Growth.const T s t
  let fee:=(stored_score_fee_growth E (c 0) K).2
  exact ⟨(c 1).add W,g_extentCap E ((c 1).add W) ((c 2).add fee)⟩
theorem bank_fee_growth (E:Growth s e) (N:Growth s n) (L:Growth s l) (M:Growth s m)
    (A:QueryCap.Grows s a) (B:QueryCap.Grows s b) {r:T→ℕ} (R:Growth s r) (K:Growth s k):
    Growth s (fun i=>reportFee (e i) (n i) (l i) (m i) (a i) (b i) (r i) (k i)):=by
  let c:=fun t:ℕ=>@Growth.const T s t
  have P:=peak_growth E K A.1
  have Am:=amp_growth B L M
  have Q:=long_growth B (show QueryCap.Grows s (fun i=>⟨(amp (b i) (l i) (m i)).width,2⟩) from ⟨Am.1,c 2⟩)
    (show QueryCap.Grows s (fun i=>⟨(peakRead (e i) (k i) (a i).width).width,2⟩) from ⟨P.1,c 2⟩) (lip_growth L M) N
  let H:=(stored_score_fee_growth E N K).1
  let v:=(c 1).add ((E.mul N).mul (A.2.add (c 5)))
  let u:=(c 1).add (E.mul (((R.add H).add (c 3)).add (c 5)))
  let copy:=(c 8).mul (((((E.mul N).add E).add N).add (c 2)).pow 2)
  exact ((((((v.add u).add P.2).add Am.2).add Q.2).add copy).add (c 9))
#print axioms bank_fee_growth
end KiwiLean.R412.BitWork.ReportPrice
