module

public import KiwiLean.SpeyerP2bcSupport.SignedRay
public import KiwiLean.SpeyerP2bcSupport.P2bFreeCrowd

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem chart_crowding_data {E : Type*} [Finite E] {n : ℕ} (M : Matroid E)
    (f : Fin n→E) (hf : Function.Injective f) (hg : range f=M.E)
    (X : Set E) (hx : X⊆M.E) :
    let N := M.comap f
    let Y := f ⁻¹' X
    Y.ncard=X.ncard ∧ zRank N Y=zRank M X ∧ N.E.ncard=M.E.ncard ∧
      zRank N N.E=zRank M M.E ∧ zRank N (N.E\Y)=zRank M (M.E\X) := by
  intro N Y
  have E : f '' Y = X := image_preimage_eq_of_subset (hx.trans hg.ge)
  have hN := chart_ground M f hg
  change N.E=univ at hN
  have H : f '' (N.E\Y) = M.E\X := by
    rw [hN]
    ext x; constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hg ▸ mem_range_self i,hi.2⟩
    · rintro ⟨hx,hn⟩
      obtain ⟨i,rfl⟩ := hg.symm ▸ hx
      exact ⟨i,⟨mem_univ _,hn⟩,rfl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [←E,ncard_image_of_injective _ hf]
  · unfold zRank N
    rw [eRk_comap,E]
  · have H' : f '' (univ : Set (Fin n)) = M.E := by rw [image_univ,hg]
    exact (congrArg Set.ncard hN).trans ((ncard_image_of_injective _ hf).symm.trans (congrArg Set.ncard H'))
  · unfold zRank N
    rw [eRk_ground,eRk_ground,chart_rank M f hg]
  · unfold zRank N
    rw [eRk_comap,H]

theorem cut_chart_underlying_minors {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (F : Set (Fin (n+2))) (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+2))
    (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    let a := levelAt s x 0
    let b := levelAt s x (Fin.last (n+1))
    let f := blockEnumeration s s x hs a
    let g := blockEnumeration s s x hs b
    range f=(M ↾ F).E ∧ range g=(M ／ F).E ∧
      canonicalBlock M s x hs a=(M ↾ F).comap f ∧
      canonicalBlock M s x hs b=(M ／ F).comap g := by
  intro x a b f g
  have H := blockEnumeration_range M s s x hs hs a
  change range f=(blockMatroid M x (x.val (s 0))).E at H
  rw [blockMatroid_first_cut M F hne s hs] at H
  have K := blockEnumeration_range M s s x hs hs b
  change range g=(blockMatroid M x (x.val (s (Fin.last (n+1))))).E at K
  rw [blockMatroid_last_cut M hg F hp s hs] at K
  refine ⟨H,K,?_,?_⟩
  · change (blockMatroid M x (x.val (s 0))).comap f = _
    rw [blockMatroid_first_cut M F hne s hs]
  · change (blockMatroid M x (x.val (s (Fin.last (n+1))))).comap g = _
    rw [blockMatroid_last_cut M hg F hp s hs]

#print axioms cut_chart_underlying_minors
#print axioms chart_crowding_data
end KiwiLean.Speyer.Structure.Cells
