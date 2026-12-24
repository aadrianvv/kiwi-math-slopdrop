import KiwiLean.S0047.EnlargedProjectedShape
import KiwiLean.S0047.EnlargedColumnMaskOccurrence
import OAI.RepresentationTheory.Saxl.Main

/-! No assumed signed square on either factor: the ordinary cyclic Saxl
theorem and the actual bottom projection of a short column-content type
supply an actual sign after horizontal addition. In particular k=2 is
included without claiming that the whole two-row square survives. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction

theorem bottom_cyclic_some {m k D:ℕ} (hm:1≤m) (mk:m≤k) (fit:(staircase m).colLen 0≤D)
    {τ:YoungDiagram} (t:Tableau (staircase m).card τ) :
    ∃p,Masked (bottomLetters k D) (staircase m) τ p:=by
  obtain ⟨f,nf⟩:=full_cyclic_support m hm τ t
  rcases either_signed_cyclic t f nf with E|E
  · exact ⟨true,Masked.of_one (stairTableau m) t (BottomDetect.compressed_cyclic fit mk t true E)⟩
  · exact ⟨false,Masked.of_one (stairTableau m) t (BottomDetect.compressed_cyclic fit mk t false E)⟩

theorem bottom_with_trivial {m k D:ℕ} (hm:1≤m) (mk:m≤k) (fit:(staircase m).colLen 0≤D)
    {τ σ:YoungDiagram} (t:Tableau (staircase m).card τ)
    (hn:0<σ.card) (height:σ.colLen 0≤k) (hs:σ.colLen 0≤D) (hf:(hAdd (staircase m) σ).colLen 0≤D) :
    ∃p,Masked (bottomLetters k D) (hAdd (staircase m) σ) (hAdd τ (rect 1 σ.card)) p:=by
  obtain ⟨p,hp⟩:=bottom_cyclic_some hm mk fit t
  let a:=canonicalTableau σ rfl
  let b:Tableau σ.card (rect 1 σ.card):=canonicalTableau (rect 1 σ.card) (by simp [rect_card])
  have S:=Masked.of_one a b (column_mask_trivial hn a b hs height)
  exact ⟨_,hp.horizontal S hf⟩

#print axioms bottom_cyclic_some
#print axioms bottom_with_trivial
end
end KiwiLean.S0047.Shape
