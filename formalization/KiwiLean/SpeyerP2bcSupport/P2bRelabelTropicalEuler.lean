module

public import KiwiLean.SpeyerP2bcSupport.P2bStableExactTagEuler

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators

variable {n : ℕ}

theorem mapped_tropical_label (M : Matroid (Fin n)) (f : Fin n≃Fin n) (w p : Fin n→ℝ) (i : Fin n) :
    f i∈tropicalLabel (M.mapEquiv f) (w ∘ f.symm) (p ∘ f.symm) ↔ i∈tropicalLabel M w p := by
  have image_mem (j : Fin n) (S : Set (Fin n)) : f j∈f '' S ↔ j∈S := by
    constructor
    · rintro ⟨x,hx,e⟩
      exact f.injective e ▸ hx
    · intro h
      exact ⟨j,h,rfl⟩
  have H : higherCoordinates (M.mapEquiv f) (w ∘ f.symm) (p ∘ f.symm) (f i) =
      f '' higherCoordinates M w p i := by
    ext u
    obtain ⟨j,rfl⟩ := f.surjective u
    simp only [higherCoordinates,mem_ofPred_eq,mapEquiv_ground_eq,Function.comp_apply,Equiv.symm_apply_apply,image_mem]
  change (f i∈(M.mapEquiv f).E ∧ f i∉(M.mapEquiv f).closure
    (higherCoordinates (M.mapEquiv f) (w ∘ f.symm) (p ∘ f.symm) (f i))) ↔ _
  rw [H,mapEquiv_ground_eq,mapEquiv_eq_map,map_closure_eq,Set.preimage_image_eq _ f.injective]
  simp only [image_mem,tropicalLabel,mem_ofPred_eq]

abbrev coloredRelabel (f : Fin n≃Fin n) : (Bool×Fin n)≃(Bool×Fin n) :=
  Equiv.prodCongr (Equiv.refl Bool) f

theorem relabel_global_demand (M : Matroid (Fin n)) (f : Fin n≃Fin n) (w₁ w₂ : Fin n→ℝ)
    (F : Finset (Bool×Fin n)) :
    (globalRawDemand (M.mapEquiv f) (w₁ ∘ f.symm) (w₂ ∘ f.symm) (F.map (coloredRelabel f).toEmbedding)).Nonempty ↔
      (globalRawDemand M w₁ w₂ F).Nonempty := by
  constructor
  · rintro ⟨q,hq⟩
    let p := q ∘ f
    refine ⟨p,?_⟩
    intro ⟨b,i⟩ h
    have K := hq (coloredRelabel f (b,i)) (Finset.mem_map.mpr ⟨_,h,rfl⟩)
    have eq : p ∘ f.symm=q := by funext j; simp [p]
    cases b
    · exact (mapped_tropical_label M f w₂ p i).mp (eq.symm ▸ K)
    · exact (mapped_tropical_label M f w₁ p i).mp (eq.symm ▸ K)
  · rintro ⟨p,hp⟩
    refine ⟨p ∘ f.symm,?_⟩
    intro x hx
    obtain ⟨⟨b,i⟩,hi,rfl⟩ := Finset.mem_map.mp hx
    have K := hp (b,i) hi
    cases b
    · exact (mapped_tropical_label M f w₂ p i).mpr K
    · exact (mapped_tropical_label M f w₁ p i).mpr K

theorem finset_powerset_map_equiv {U : Type*} [DecidableEq U] (f : U≃U) (s : Finset U) :
    (s.map f.toEmbedding).powerset = s.powerset.map (Finset.mapEmbedding f.toEmbedding).toEmbedding := by
  ext T
  constructor
  · intro ht
    have K : (T.map f.symm.toEmbedding).map f.toEmbedding=T := by
      rw [Finset.map_map]; simp
    apply Finset.mem_map.mpr
    refine ⟨T.map f.symm.toEmbedding,Finset.mem_powerset.mpr ?_,K⟩
    apply (Finset.map_subset_map (f:=f.toEmbedding)).mp
    rw [K]
    exact Finset.mem_powerset.mp ht
  · rintro h
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_powerset.mpr ((Finset.map_subset_map (f:=f.toEmbedding)).mpr (Finset.mem_powerset.mp hY))

theorem relabel_stable_mixed_euler (M : Matroid (Fin n)) (f : Fin n≃Fin n) (w₁ w₂ : Fin n→ℝ)
    (F G : Finset (Bool×Fin n)) :
    stableMixedEuler (M.mapEquiv f) (w₁ ∘ f.symm) (w₂ ∘ f.symm)
      (F.map (coloredRelabel f).toEmbedding) (G.map (coloredRelabel f).toEmbedding) =
        stableMixedEuler M w₁ w₂ F G := by
  rw [stableMixedEuler,stableMixedEuler,finset_powerset_map_equiv,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro H _
  change (-1:ℚ)^(H.map (coloredRelabel f).toEmbedding).card *
    stableDemandIndicator (M.mapEquiv f) (w₁ ∘ f.symm) (w₂ ∘ f.symm)
      (F.map (coloredRelabel f).toEmbedding∪H.map (coloredRelabel f).toEmbedding)=_
  rw [Finset.card_map,←Finset.map_union]
  simp only [stableDemandIndicator,relabel_global_demand]

theorem stableMixedEuler_zero_for_unlabelled (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) {i : Fin (n+1)} (hi : M.IsNonloop i)
    (F G : Finset (Bool×Fin (n+1))) (h₁ : (true,i)∈G) (h₂ : (false,i)∈G) :
    stableMixedEuler M w₁ w₂ F G=0 := by
  let f := Equiv.swap i 0
  have H : f i=0 := Equiv.swap_apply_left i 0
  have hn : (M.mapEquiv f).IsNonloop 0 := by
    apply indep_singleton.mp
    rw [mapEquiv_indep_iff,Set.image_singleton,show f.symm 0=i from f.symm_apply_eq.mpr H.symm]
    exact hi.indep
  have j₁ : (true,0)∈G.map (coloredRelabel f).toEmbedding :=
    Finset.mem_map.mpr ⟨(true,i),h₁,by simp [coloredRelabel,H]⟩
  have j₂ : (false,0)∈G.map (coloredRelabel f).toEmbedding :=
    Finset.mem_map.mpr ⟨(false,i),h₂,by simp [coloredRelabel,H]⟩
  rw [←relabel_stable_mixed_euler M f w₁ w₂ F G]
  exact stableMixedEuler_zero_for_unlabelled_zero _ _ _ hn _ _ j₁ j₂

#print axioms stableMixedEuler_zero_for_unlabelled
end KiwiLean.Speyer.Structure.Cells
