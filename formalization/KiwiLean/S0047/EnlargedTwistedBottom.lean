import KiwiLean.S0047.EnlargedBoundaryBottom
import KiwiLean.S0047.EnlargedArmTransfer
import KiwiLean.S0047.EnlargedColumnLoads
/-! The sign representation on the six staircase labels is coupled with
the actual two-row arm constituent. This is a genuine masked occurrence in
one sign, as required by the orthogonal-twist argument. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction Shape

theorem standalone_bottom {D b s:ℕ} (big:3≤D) {ν:YoungDiagram}
    (S:SomeSign (armShape b s) ν) :
    6≤(hAdd (rect 6 1) ν).colLen 0 ∧
    ∃p,Masked (bottomLetters 3 D) (hAdd (staircase 3) (armShape b s))
      (hAdd (rect 6 1) ν) p:=by
  constructor
  · have H:0<(hAdd (rect 6 1) ν).rowLen 5:=by rw [hAdd_row,rect_row];simp
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr H)
  · have h:(staircase 3).colLen 0≤D:=by simpa only [staircase_colLen,Nat.sub_zero] using big
    let t:Tableau (staircase 3).card (rect 6 1):=canonicalTableau _ (by rw [rect_card,staircase_card])
    obtain ⟨p,hp⟩:=bottom_cyclic_some (by decide:1≤3) (show 3≤3 by decide) h t
    obtain ⟨q,sz,Q⟩:=S
    have low:(armShape b s).colLen 0≤2:=twoRow_height .. 
    have hs:(armShape b s).colLen 0≤D:=by omega
    have arm:Masked (bottomLetters 3 D) (armShape b s) ν q:=by
      refine ⟨sz,hs,?_⟩
      intro n a v
      exact compressed_of_injective a v q _ (bottom_short_injective hs (by omega)) (Q n a v)
    exact ⟨_,hp.horizontal arm (hAdd_bounded h hs)⟩

#print axioms standalone_bottom
end
end KiwiLean.S0047.ColumnLR
