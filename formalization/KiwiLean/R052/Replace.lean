module

public import KiwiLean.R052.Spacing
public import KiwiLean.R052.Reduction

@[expose] public section

open Finset
namespace KiwiLean.R052

/-- Select an extra point in the hull of each consecutive block.
The order separates the choices and independence excludes the old vertices. -/
theorem replacement {α : Type*} [DecidableEq α] {P : Finset α} {q : ℕ}
    (H : Hull P q) {f : α → ℕ} (ord : OrderedHull H f) {E X : Finset α}
    (xp : X ⊆ P) (ind : ∀ x ∈ X, x ∉ H.cl (X.erase x)) (occ : Occupied H X)
    (loc : ∀ T ⊆ X, T.card ≤ q → ∀ y ∈ H.cl T, ∃ x ∈ T, y ∈ H.cl (insert x E))
    {m : ℕ} (size : q*m ≤ X.card) :
    ∃ Y ⊆ P, Y.card = m ∧ Disjoint Y X ∧ ∀ y ∈ Y, ∃ x ∈ X, y ∈ H.cl (insert x E) := by
  obtain ⟨W,hw,sep⟩ := many_blocks f (ord.inj.mono (coe_subset.mpr xp)) q m size
  choose y hy out using fun i => occ (W i) (hw i).1 (hw i).2
  have mono : StrictMono (f ∘ y) := by
    intro i j ij
    obtain ⟨_,_,b,hb,_,yb⟩ := ord.between _ ((hw i).1.trans xp) _ (hy i)
    obtain ⟨a,ha,_,_,ay,_⟩ := ord.between _ ((hw j).1.trans xp) _ (hy j)
    exact lt_of_le_of_lt yb ((sep i j ij b hb a ha).trans_le ay)
  refine ⟨univ.image y,?_,?_,disjoint_left.mpr ?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact H.inside _ (hy i)
  · rw [card_image_of_injective _ mono.injective.of_comp,card_univ,Fintype.card_fin]
  · intro z hz zx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have sub : W i ⊆ X.erase (y i) := fun _ h =>
      mem_erase.mpr ⟨fun e => out i (e ▸ h),(hw i).1 h⟩
    exact ind _ zx (H.mono sub (hy i))
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,hm⟩ := loc _ (hw i).1 (hw i).2.le _ (hy i)
    exact ⟨x,(hw i).1 hx,hm⟩

#print axioms replacement

end KiwiLean.R052
