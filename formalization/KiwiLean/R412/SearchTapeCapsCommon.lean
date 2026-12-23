import KiwiLean.R412.SearchTapeFacePower

/-! Uniform bills for actual board-facing signed strip probes. The
ruler length can change across guessed edges: one fixed power covers
all of them, including the scans that read those lengths. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump.Exact
variable {X I E L:Type} {N m:ℕ} {n:E→ℕ}
def allStripCap (u rank:ℕ):QueryCap:=
  ⟨u+cellWidth (u+u),u+3*rank+5+(u+u+cellFee (u+u)+4)+6*rank+7⟩
theorem cellFee_increasing : Monotone cellFee:=by
  intro a b h;unfold cellFee cmpCap quotCap qUnit invBill;gcongr
theorem QueryCap.enlarge {a b:QueryCap} {z:QRead} (A:a.Holds z) (W:a.width≤b.width) (K:a.fee≤b.fee):
    b.Holds z:=⟨A.1,A.2.1.trans W,A.2.2.trans K⟩
noncomputable def stripExponent := Classical.choose FeeBounds.uniform_part_cap

theorem uniform_strip_bills [DecidableEq X] (p:FacePage X I E N m n)
    (T:Tables X I L E N m n) (r:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (ok:y.ok) (H:p.Reads T y)
    (w k deg ids rank:ℕ) (C:p.RawCaps y w k) (R:∀e,n e≤deg ∧ (r e).2≤rank)
    (S:∀e,(p.labels e).length≤ids) (j:Fin (N+1)) (e:E) (u:Bool) (x z:X):
    let U:=(deg+ids+p.source.length+m+M+w+k+2)^stripExponent
    (⟨w,faceProbeFee m k⟩:QueryCap).Holds (p.rawDistance y j e x z) ∧
    (allStripCap U rank).Holds (p.paidPart r M y j e u x) ∧
    (allStripCap U rank).Holds (p.paidMetric r M y j e x z):=by
  have P:=Classical.choose_spec FeeBounds.uniform_part_cap
  intro U
  let a:=partCap (n e) (p.labels e).length p.source.length m M w k
  have z0:n e+(p.labels e).length+p.source.length+m+M+w+k+2≤deg+ids+p.source.length+m+M+w+k+2:=by have d:=(R e).1;have t:=S e;omega
  have B:a.width+a.fee≤U:=(P (n e) (p.labels e).length p.source.length m M w k).trans (Nat.pow_le_pow_left z0 stripExponent)
  have W:a.width≤U:=by omega
  have K:a.fee≤U:=by omega
  have S2:a.width+a.width≤U+U:=Nat.add_le_add W W
  have G:=p.query_fees T r M y ok H w k C j e u x z
  have hW:cellWidth (a.width+a.width)≤cellWidth (U+U):=by unfold cellWidth;omega
  have hK:=cellFee_increasing S2
  have rr:=(R e).2
  refine ⟨G.1,G.2.1.enlarge ?_ ?_,G.2.2.enlarge ?_ ?_⟩
  · change a.width≤U+cellWidth (U+U);omega
  · change a.fee+3*(r e).2+5≤U+3*rank+5+(U+U+cellFee (U+U)+4)+6*rank+7;omega
  · change cellWidth (a.width+a.width)≤U+cellWidth (U+U);omega
  · change a.fee+a.fee+cellFee (a.width+a.width)+4+6*(r e).2+7≤U+3*rank+5+(U+U+cellFee (U+U)+4)+6*rank+7;omega

#print axioms cellFee_increasing
#print axioms uniform_strip_bills
end KiwiLean.R412.BitWork
