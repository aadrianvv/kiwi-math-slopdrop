import KiwiLean.S0047.FiniteEvenCoreGeometry
import KiwiLean.S0047.RankedReduction
import OAI.RepresentationTheory.Saxl.DominatedSupport
/-! Remove and restore a first-row strip in the target. Each column and row
packet on the source is supplied by its actual trivial square constituent. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
def stripRemainder (μ:YoungDiagram) (k:ℕ):YoungDiagram:=colTruncate μ (μ.rowLen 0-k)
theorem strip_restore {μ:YoungDiagram} {k:ℕ} (room:μ.rowLen 1+k≤μ.rowLen 0):
    hAdd (stripRemainder μ k) (rect 1 k)=μ:=by
  apply eq_of_rows;intro i
  rw [hAdd_row,stripRemainder,colTruncate_rowLen,rect_row]
  by_cases z:i=0
  · subst i;simp;omega
  · have H:=μ.rowLen_anti 1 i (by omega)
    rw [ite_eq_right (by omega:¬i<1)];omega

private theorem packet_row (v:List ℕ) (positive:0<v.sum):
    SomeSign (rowsShape v) (rect 1 v.sum):=by
  let a:=canonicalTableau (rowsShape v) (show (rowsShape v).card=v.sum by rw [rowsShape,card_transpose,columnShape_card])
  let t:=canonicalTableau (rect 1 v.sum) (show (rect 1 v.sum).card=v.sum by rw [rect_card,one_mul])
  apply SomeSign.of_ordinary a t
  rw [trivial_square_multiplicity a t (by rw [rect_col];simp [positive])];decide

theorem trivial_packets_both {u c d mid fs:List ℕ} {τ:YoungDiagram}
    (A:Both (rowsShape u) τ) (C:0<c.sum) (D:0<d.sum)
    (turn:ConjugateTable (u++c) mid) (perm:(mid++d).Perm fs):
    Both (rowsShape fs) (hAdd τ (rect 1 (c.sum+d.sum))):=by
  have h:=A.vertical (packet_row c C)
  rw [←rowsShape_append] at h
  have b:Both (rowsShape mid) (hAdd τ (rect 1 c.sum)):=by
    intro p;rw [←source_turn turn];exact (h p).source_transpose
  have H:=b.vertical (packet_row d D)
  rw [←rowsShape_append,rowsShape_perm perm] at H
  have eq:hAdd (hAdd τ (rect 1 c.sum)) (rect 1 d.sum)=hAdd τ (rect 1 (c.sum+d.sum)):=by
    apply eq_of_rows;intro i;simp only [hAdd_row,rect_row];split_ifs <;> omega
  rwa [eq] at H

theorem source_as_rows (i:Fin 55):rowsShape (finiteSourceRows i)=finiteSource i:=by
  have pos:∀j:Fin 55,∀k∈finiteSourceRows j,0<k:=by decide
  have E:(finiteSource i).rowLens=finiteSourceRows i:=rowLens_ofRowLens_eq_self (pos i)
  rw [←E,rowsShape_rowLens]


attribute [local irreducible] signedMultiplicity in
theorem supported_remainder {n k:ℕ} {α:YoungDiagram} (src:Tableau n α)
    (proved:OptimalSplitSource src) (μ:YoungDiagram) (size:μ.card=n+k)
    (room:μ.rowLen 1+k≤μ.rowLen 0) (width:2+k≤μ.rowLen 0) (height:3≤μ.colLen 0):
    Both α (stripRemainder μ k):=by
  let τ:=stripRemainder μ k
  have rest:hAdd τ (rect 1 k)=μ:=strip_restore room
  have E:=congrArg YoungDiagram.card rest
  rw [hAdd_card,rect_card,one_mul] at E
  have sz:τ.card=n:=by omega
  have w:2≤τ.rowLen 0:=by
    change 2≤(colTruncate μ (μ.rowLen 0-k)).rowLen 0
    rw [colTruncate_rowLen];omega
  have h:3≤τ.colLen 0:=by
    have H:0<μ.rowLen 2:=mem_iff_lt_rowLen.mp (show (2,0)∈μ from mem_iff_lt_colLen.mpr (by omega))
    have R:0<τ.rowLen 2:=by
      change 0<(colTruncate μ (μ.rowLen 0-k)).rowLen 2
      rw [colTruncate_rowLen];omega
    exact mem_iff_lt_colLen.mp (show (2,0)∈τ from mem_iff_lt_rowLen.mpr R)
  have need:ExteriorRequired τ:=by unfold ExteriorRequired;omega
  let T:=canonicalTableau τ sz
  obtain ⟨plus,minus⟩:=proved.double_required τ T need
  intro p
  apply Occurs.from_one src T
  cases p <;> assumption
#print axioms trivial_packets_both
#print axioms supported_remainder
end
end KiwiLean.S0047.FiniteCore
