import KiwiLean.S0047.EnlargedExtendAdjacent
import KiwiLean.S0047.EnlargedGapPortSupport
/-! True split transfer for the odd-column two-path top endcap, using the same actual target. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

theorem extend_by_gap_two {D k r:ℕ} (sep:k<r)
    {α:YoungDiagram} (L:List (ℕ×ℕ))
    (sz:(wt L).card=2*r+2) (ht:(wt L).colLen 0≤4) (odd:∃j,(wt L).colLen j%2=1)
    (room:(ShortColumns.shape r 2).transpose.colLen 0≤D)
    (fit:(hAdd α (ShortColumns.shape r 2).transpose).colLen 0≤D)
    (left:∀p,Masked (bottomLetters k D) α (inn L) p):
    ∀p,Masked (bottomLetters (2*r+3) D) (hAdd α (ShortColumns.shape r 2).transpose) (out L) p:=by
  let a:=canonicalTableau (ShortColumns.shape r 2).transpose ((YoungDiagram.card_transpose _).trans (Balance.short_card r 2))
  let t:=canonicalTableau _ sz
  obtain ⟨q,Hq⟩:=output_projected_some_sign a t room _ (Balance.two_paths r a a (wt L) t ht odd)
  have B:=Masked.of_one a t Hq
  have extend (p:Bool):Masked (bottomLetters (2*r+3) D) (hAdd α (ShortColumns.shape r 2).transpose) (out L) (p==q):=by
    apply masked_column_induction L (fun i=>i.val) (fun i=>i.val) k _ _ _ _ (left p) B fit
    · intro i h;unfold bottomLetters at h;change (finProdFinEquiv.symm i).1.val+(finProdFinEquiv.symm i).2.val<k;omega
    · intro i h;change r≤Balance.output i ∧ Balance.output i≤2*r+3 at h
      unfold Balance.output at h;change k≤(finProdFinEquiv.symm i).1.val+(finProdFinEquiv.symm i).2.val;omega
    · intro i h;unfold bottomLetters at *;omega
    · intro i h;exact h.2
  intro p
  have Z:=extend (p==q)
  cases p <;> cases q <;> exact Z

#print axioms extend_by_gap_two
end
end KiwiLean.S0047.ColumnLR

