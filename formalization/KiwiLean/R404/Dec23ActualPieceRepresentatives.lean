import KiwiLean.R404.Dec23TerminalCellArea
import Mathlib.Data.Set.Finite.Basic
/-! There is no assumed random labelling: choose a genuine finite
transversal of the walk components on any finite seed set. The Boolean
terminal oracle does not change under this choice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set KiwiLean.R398.Arm
open scoped Classical

theorem actual_piece_representatives (U:Set Site)(seeds:Finset Site):
    ∃A:Finset Site,A⊆seeds ∧ (∀x∈A,∀y∈A,x≠y→¬Walk U x y) ∧
        ∀x∈seeds,∃y∈A,sitePiece U x=sitePiece U y:=by
  let c:=sitePiece U
  have sur:(seeds:Set Site).SurjOn c (seeds.image c):=by
    intro C HC
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp HC
    exact ⟨x,hx,rfl⟩
  obtain ⟨A,sub,inj,image⟩:=Finset.exists_subset_injOn_image_eq_of_surjOn _ _ sur
  refine ⟨A,sub,?_,?_⟩
  · intro x hx y hy ney path
    apply ney (inj hx hy _)
    ext z
    exact ⟨fun xy=>path.symm.trans xy,fun yz=>path.trans yz⟩
  · intro x hx
    have H:c x∈A.image c:=image.symm ▸ Finset.mem_image_of_mem c hx
    obtain ⟨y,hy,eq⟩:=Finset.mem_image.mp H
    exact ⟨y,hy,eq.symm⟩

#print axioms actual_piece_representatives
end KiwiLean.R404.Triangular.RecordCross
end
