import KiwiLean.S0047.EnlargedAdaptiveCapacity
import KiwiLean.S0047.EnlargedMarkedSubdiagram
import KiwiLean.S0047.EnlargedBandSrcBandBandGluing
import KiwiLean.S0047.EnlargedBandSrcBandBandAllocationLists
import KiwiLean.S0047.EnlargedBandSrcBandBandCriterion
import KiwiLean.S0047.LargeWitness
/-! Genuine physical signed transfer for an adaptive-width, adaptive-depth
marked band; valid for every index at least ten, not just 22 and above.
If it fails, the actual target's first q columns have an explicit small
sum. This alternative alone does not settle the residual simplexes. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape ShortTail ShortTail.Greedy

theorem adaptive_marked_band {n M b δ r d q:ℕ} (hm:10≤M) (hδ:δ≤1) (hr:r=2*b+δ)
    (dl:1≤d) (du:d≤4) (qmax:q≤8) (clear:d*q+7+d≤2*M-1)
    (t:Tableau n (candidate M b δ)) (x y:ℕ) (l:List ℕ)
    (μ:YoungDiagram) (orig:μ=columnShape ((x+3)::(y+2)::l)) (V:Tableau n μ)
    (K:2*M-1≤rowPrefix (columnShape (x::y::l)) d)
    (R:r≤bandCapacity (columnShape (x::y::l)) d q):
    ∀p,0<signedMultiplicity t V p:=by
  obtain ⟨s,e,ps,inc,sc,ec,p1,p2,ab,ex,away,ev,wi,⟨E,Er,Ec⟩,⟨J,Jr,Jc⟩⟩:=
    band_subdiagram_columns (columnShape (x::y::l)) (2*M-1) r d q dl K clear R
  let a:=canonicalTableau (ShortColumns.shape b δ) ((ShortColumns.card b δ hδ).trans hr.symm)
  apply signed_of_reserved_subband hm t x y l μ orig V s
    (sc.trans (candidateBandSize_eq (by omega:4≤M) hδ hr t).symm) inc
  intro u
  exact candidateBandWord_support_of_columns (by omega:4≤M) hδ hr du t a a ps
    p1 p2 ab ex away s e ec ev (wi.trans qmax) E Er Ec J Jr Jc u

theorem adaptive_signed_or_short_prefix (n:ℕ) (hn:65≤n) (d q:ℕ)
    (dl:1≤d) (du:d≤4) (qmax:q≤8) (clear:d*q+7+d≤2*parityIndex n-1)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ d):
    (∀p,0<signedMultiplicity (largeTableau n hn) V p) ∨ (μ.transpose.rowLens.take q).sum≤2*armRadius n+3+q*(d+1):=by
  have P:3≤μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
  have Q:2≤μ.colLen 1:=YoungDiagram.mem_iff_lt_colLen.mp N
  have row:1<μ.rowLen 1:=YoungDiagram.mem_iff_lt_rowLen.mp N
  have width:=row.trans_le (μ.rowLen_anti 0 1 (by decide))
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le width
  let l:=(List.range k).map fun i=>μ.colLen (2+i)
  have C:μ.transpose.rowLens=μ.colLen 0::μ.colLen 1::l:=by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  let x:=μ.colLen 0-3;let y:=μ.colLen 1-2
  have eq:μ.transpose.rowLens=(x+3)::(y+2)::l:=by simpa only [x,y,Nat.sub_add_cancel P,Nat.sub_add_cancel Q] using C
  have orig:μ=columnShape ((x+3)::(y+2)::l):=by rw [←eq,Shape.original_columns]
  obtain good|bad:=marked_capacity_alternative x y l (armRadius n) d q
  · have K:2*parityIndex n-1≤rowPrefix (columnShape (x::y::l)) d:=by
      have T:=reserve_at x y l d; rw [←orig] at T;omega
    let m:=parityIndex n;let r:=armRadius n
    have hm:=parityIndex_ge_ten hn
    have E:candidate m (r/2) (r%2)=largeDiagram n hn:=by
      rw [candidate_eq_enlarged _ _ _ (by omega)]
      unfold largeDiagram
      congr 1 ;omega
    let a:Tableau n (candidate m (r/2) (r%2)):=E.symm ▸ largeTableau n hn
    have s:=adaptive_marked_band hm (by omega:r%2≤1) (by omega:r=2*(r/2)+r%2)
      dl du qmax clear a x y l μ orig V K good
    left;intro p;rw [←signedMultiplicity_shape E rfl a (largeTableau n hn) V V p];exact s p
  · right;simpa only [eq] using bad

#print axioms adaptive_signed_or_short_prefix
end
end KiwiLean.S0047.Marked
