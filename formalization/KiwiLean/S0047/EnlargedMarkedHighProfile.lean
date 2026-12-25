import KiwiLean.S0047.EnlargedMarkedSubdiagram
import KiwiLean.S0047.EnlargedMarkedCapacity
import KiwiLean.S0047.EnlargedBandSrcBandBandGluing
import KiwiLean.S0047.EnlargedBandSrcBandBandAllocationLists
import KiwiLean.S0047.EnlargedBandSrcBandBandCriterion
import KiwiLean.S0047.EnlargedEveryDense

/-! The two manuscript branches are evaluated on the *same* original target.
For every sufficiently large index, the high first-four-row range is now
reduced to no character or constituent assumptions. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape ShortTail ShortTail.Greedy

theorem actual_marked_capacity {n M b δ r:ℕ} (hm:22≤M) (hδ:δ≤1) (hr:r=2*b+δ)
    (t:Tableau n (candidate M b δ)) (x y:ℕ) (l:List ℕ)
    (μ:YoungDiagram) (orig:μ=columnShape ((x+3)::(y+2)::l)) (V:Tableau n μ)
    (K:2*M-1≤rowPrefix (columnShape (x::y::l)) 4)
    (R:r≤bandCapacity (columnShape (x::y::l)) 4 8):
    ∀p,0<signedMultiplicity t V p:=by
  obtain ⟨s,e,ps,inc,sc,ec,p1,p2,ab,ex,away,ev,wi,⟨E,Er,Ec⟩,⟨J,Jr,Jc⟩⟩:=
    band_subdiagram_columns (columnShape (x::y::l)) (2*M-1) r 4 8 (by decide) K (by omega) R
  let a:=canonicalTableau (ShortColumns.shape b δ) ((ShortColumns.card b δ hδ).trans hr.symm)
  apply signed_of_reserved_subband (by omega:10≤M) t x y l μ orig V s
    (sc.trans (candidateBandSize_eq (by omega:4≤M) hδ hr t).symm) inc
  intro u
  exact candidateBandWord_support_of_columns (by omega:4≤M) hδ hr (by decide:4≤4) t a a ps
    p1 p2 ab ex away s e ec ev wi E Er Ec J Jr Jc u

theorem large_high_profile (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (x y:ℕ) (l:List ℕ)
    (cols:μ.transpose.rowLens=(x+3)::(y+2)::l) (high:2*parityIndex n+4≤rowPrefix μ 4):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n
  let z:=columnShape (x::y::l)
  have orig:μ=columnShape ((x+3)::(y+2)::l):=by rw [←cols,Shape.original_columns]
  have K:2*m-1≤rowPrefix z 4:=by
    have H:=reserve_four x y l
    rw [←orig] at H
    change 2*parityIndex n-1≤rowPrefix (columnShape (x::y::l)) 4
    omega
  by_cases test:r≤bigPairRoom ((x::y::l).take 8)
  · have R:=test.trans (prefix_room_le_actual _ 8)
    have E:candidate m (r/2) (r%2)=largeDiagram n hn:=by
      rw [candidate_eq_enlarged _ _ _ (by omega)]
      unfold largeDiagram
      congr 1 ;omega
    let a:Tableau n (candidate m (r/2) (r%2)):=E.symm ▸ largeTableau n hn
    have g:=actual_marked_capacity hm (by omega:r%2≤1) (by omega:r=2*(r/2)+r%2)
      a x y l μ orig V K R
    intro p;rw [←signedMultiplicity_shape E rfl a (largeTableau n hn) V V p];exact g p
  · have d:denseEight μ (armRadius n):=by
      unfold denseEight
      simp only [cols,List.take_succ_cons,Nat.add_sub_cancel]
      exact ⟨by omega,by omega,Nat.lt_of_not_ge test⟩
    obtain ⟨A,B⟩:=large_dense_at_index n hn hm μ V d
    rintro (_|_) <;>assumption

#print axioms large_high_profile
end
end KiwiLean.S0047.Marked

