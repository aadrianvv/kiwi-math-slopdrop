import KiwiLean.S0047.EnlargedSelectiveColumn
import KiwiLean.S0047.EnlargedShapeIntervals
/-! Appending a rectangle of equal column heights at its unique fixed
pair-output to a signed lower packet. Both signs then survive columnwise
LR whenever this rectangle contributes the trivial shape. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

theorem extend_by_rectangle {D k u b:ℕ} (pos:0<u*b) (sep:k<u)
    {α:YoungDiagram} (L:List (ℕ×ℕ))
    (right:(wt L)=rect 1 (u*b)) (room:(rect u b).colLen 0≤D)
    (fit:(hAdd α (rect u b)).colLen 0≤D)
    (left:∀p,Masked (bottomLetters k D) α (inn L) p):
    ∀p,Masked (bottomLetters u D) (hAdd α (rect u b)) (out L) p:=by
  let a:=canonicalTableau (rect u b) (rect_card u b)
  let t : Tableau (u*b) (rect 1 (u*b)) := canonicalTableau (rect 1 (u*b)) (by simp only [rect_card,Nat.one_mul])
  let J:Fin (D*D)→Prop:=fun i=>Balance.output i∈({u}:Set ℕ)
  have B:Masked J (rect u b) (wt L) true:=by
    rw [right]
    exact Masked.of_one a t (equal_columns_at_single_output pos a t room)
  intro p
  have E:Masked (bottomLetters u D) (hAdd α (rect u b)) (out L) (p==true):=by
    apply masked_column_induction L (fun i=>i.val) (fun i=>i.val) k _ _ _ _ (left p) B fit
    · intro i h;unfold bottomLetters at h;change (finProdFinEquiv.symm i).1.val+(finProdFinEquiv.symm i).2.val<k;omega
    · intro i h;change Balance.output i=u at h;unfold Balance.output at h
      change k≤(finProdFinEquiv.symm i).1.val+(finProdFinEquiv.symm i).2.val;omega
    · intro i h;unfold bottomLetters at *;omega
    · intro i h
      change Balance.output i=u at h;unfold Balance.output at h;unfold bottomLetters;omega
  cases p <;>exact E
#print axioms extend_by_rectangle
end
end KiwiLean.S0047.ColumnLR

