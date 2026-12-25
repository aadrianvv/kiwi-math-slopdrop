import KiwiLean.S0047.EnlargedTwistedCutShape
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Shape ShortTail
theorem k_ordered_columns {k m b s:ℕ} (hk:2≤k) (hm:2*k≤m) (hs:1≤s):
    let B:=cutTop k m b s
    let C:=cutMid k m
    let T:=cutBottom k b s
    let E:=hAdd B C
    let A:=enlarged m b s (by omega) hs
    B.transpose.rowLens++C.transpose.rowLens=E.transpose.rowLens ∧
    E.transpose.rowLens++T.transpose.rowLens=A.transpose.rowLens ∧
    k=B.transpose.rowLens.length ∧ (∀j,E.transpose.rowLens.length≤j→A.colLen j≤k):=by
  dsimp only
  have topW:(cutTop k m b s).rowLen 0=k:=by rw [cutTop_rows];split_ifs <;>omega
  have topMin:(cutTop k m b s).rowLen (m-k)=k:=by rw [cutTop_rows];split_ifs <;>omega
  have midW:(cutMid k m).rowLen 0=m-2*k:=by rw [cutMid_rows];omega
  have midStop:(cutMid k m).rowLen (m-k)=0:=by rw [cutMid_rows];omega
  have midMin:(cutMid k m).rowLen (k-1)=m-2*k:=by rw [cutMid_rows];omega
  have botStop:(cutBottom k b s).rowLen k=0:=by rw [cutBottom_rows _ _ _ hs];split_ifs <;>omega
  have topLo (x:ℕ) (a:x∈(cutTop k m b s).transpose.rowLens):m-k<x:=by
    obtain ⟨j,hj,rfl⟩:=member_col _ a
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [topMin];omega))
  have midBound (x:ℕ) (a:x∈(cutMid k m).transpose.rowLens):k≤x ∧ x≤m-k:=by
    obtain ⟨j,hj,rfl⟩:=member_col _ a
    constructor
    · have h:k-1<(cutMid k m).colLen j:=YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [midMin];omega))
      omega
    · by_contra! h
      have X:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h);rw [midStop] at X;omega
  have botBound (x:ℕ) (a:x∈(cutBottom k b s).transpose.rowLens):x≤k:=by
    obtain ⟨j,_,rfl⟩:=member_col _ a
    by_contra! h
    have X:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h);rw [botStop] at X;omega
  have J:=hAdd_columns_ordered (cutTop k m b s) (cutMid k m)
    (fun x X y Y=>(midBound y Y).2.trans (topLo x X).le)
  refine ⟨J,?_,by rw [YoungDiagram.length_rowLens,YoungDiagram.colLen_transpose,topW],?_⟩
  · rw [←cut_full_shape hk hm hs]
    apply hAdd_columns_ordered
    intro x X y Y
    rw [←J] at X
    rcases List.mem_append.mp X with U|V
    · have h:=topLo _ U;have h':=botBound _ Y;omega
    · exact (botBound _ Y).trans (midBound _ V).1
  · intro j hj
    rw [YoungDiagram.length_rowLens,YoungDiagram.colLen_transpose,hAdd_row,topW,midW] at hj
    rw [enlarged_colLen]
    unfold enlargedHeight
    split_ifs <;>omega

#print axioms k_ordered_columns
end
end KiwiLean.S0047.ColumnLR
