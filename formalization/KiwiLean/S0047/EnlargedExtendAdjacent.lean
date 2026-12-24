import KiwiLean.S0047.EnlargedAdjacentMasked
import KiwiLean.S0047.EnlargedShapeIntervals
/-! Appending a genuine adjacent pair of columns to a previously signed
bottom packet. Both signs survive simultaneously, with no unspecified
representation-theoretic input on the new pair or the joined target. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

theorem extend_by_adjacent {D k r:ℕ} (hr:2≤r) (sep:k<r)
    {α:YoungDiagram} (L:List (ℕ×ℕ))
    (sz:(wt L).card=2*r+1) (ht:(wt L).colLen 0≤4)
    (room:(ShortColumns.shape r 1).transpose.colLen 0≤D)
    (fit:(hAdd α (ShortColumns.shape r 1).transpose).colLen 0≤D)
    (left:∀p,Masked (bottomLetters k D) α (inn L) p):
    ∀p,Masked (bottomLetters (r+1) D) (hAdd α (ShortColumns.shape r 1).transpose) (out L) p:=by
  let a:=Balance.neighborTableau r
  let t:=canonicalTableau _ sz
  obtain ⟨q,Hq⟩:=adjacent_projected hr a t ht room
  have B:=Masked.of_one a t Hq
  have extend (p:Bool):Masked (bottomLetters (r+1) D) (hAdd α (ShortColumns.shape r 1).transpose) (out L) (p==q):=by
    apply masked_column_induction L (fun i=>i.val) (fun i=>i.val) k _ _ _ _ (left p) B fit
    · intro i h;unfold bottomLetters at h;change (finProdFinEquiv.symm i).1.val+(finProdFinEquiv.symm i).2.val<k;omega
    · intro i h;change r≤Balance.output i ∧ Balance.output i≤r+1 at h
      unfold Balance.output at h;change k≤(finProdFinEquiv.symm i).1.val+(finProdFinEquiv.symm i).2.val;omega
    · intro i h;unfold bottomLetters at *;omega
    · intro i h;exact h.2
  intro p
  have Z:=extend (p==q)
  cases p <;> cases q <;> exact Z

#print axioms extend_by_adjacent
end
end KiwiLean.S0047.ColumnLR

