import KiwiLean.PavingExtremal.Wave49_1Rank3Realize
import Mathlib.Combinatorics.Matroid.Map

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E]

theorem rank3_basis_shape (P : Hyperplanes E 3) {H G : Finset E}
    (hH : H∈P.blocks) (hG : G∈P.blocks)
    (hrest : ∀ J∈P.blocks,J≠H → J≠G → J.card=2) (B : Finset E) :
    B∈bases P ↔ B.card=3 ∧ ¬B⊆H ∧ ¬B⊆G := by
  rw [mem_bases]
  refine ⟨fun ⟨h,k⟩ => ⟨h,k _ hH,k _ hG⟩,?_⟩
  rintro ⟨hc,nh,ng⟩
  refine ⟨hc,fun J hJ hj => ?_⟩
  by_cases e : J=H
  · exact nh (e ▸ hj)
  by_cases f : J=G
  · exact ng (f ▸ hj)
  have p := Finset.card_le_card hj
  rw [hc,hrest J hJ e f] at p
  omega

omit [Fintype E] in
theorem map_pointed_finsets (H K : Finset E) {x y : E} (hx : x∈H) (hy : y∈K)
    (he : H.card=K.card) :
    ∃ σ : Equiv.Perm E,H.map σ.toEmbedding=K ∧ σ x=y := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq H K he
  have hm : σ x∈K := hσ ▸ (Finset.mem_map.mpr ⟨x,hx,rfl⟩ :
    σ x∈ H.map σ.toEmbedding)
  let τ := Equiv.swap (σ x) y
  have hτ : K.map τ.toEmbedding=K := by
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    change Equiv.swap (σ x) y a∈K
    rw [Equiv.swap_apply_def]
    split <;> try exact hy
    split <;> assumption
  refine ⟨σ.trans τ,?_,Equiv.swap_apply_left _ _⟩
  change H.map (σ.toEmbedding.trans τ.toEmbedding)=K
  rw [←Finset.map_map,hσ,hτ]

theorem rank3_optimum_structure {M : Matroid E} (p : PavingInput M 3)
    (hN : 5≤Fintype.card E) :
    (Fintype.card E-1)*(Fintype.card E-3)≤(matroidBases M).card ∧
    ((matroidBases M).card=(Fintype.card E-1)*(Fintype.card E-3) →
      ∃ H : Finset E, ∃ x∈H, H.card=Fintype.card E-2 ∧
        ∀ B : Finset E, M.IsBase B ↔
          B.card=3 ∧ ¬B⊆H ∧ ¬B⊆insert x (outside H)) := by
  let P := fromMatroid p (by decide) (by omega)
  have hb : matroidBases M=bases P := by
    ext B
    exact (mem_matroidBases M B).trans (mem_fromMatroid_bases p (by decide) (by omega) B).symm
  obtain ⟨H,hH,hLargest⟩ := exists_largest_block P (by omega)
  have q := rank3_numeric P hN H hH hLargest
  rw [hb]
  refine ⟨q.1,?_⟩
  intro h
  obtain ⟨ho,he⟩ := q.2 h
  obtain ⟨x,hx,G,hG,hShape,hrest⟩ := equality_two_lines P H hH (by omega) he
  have hc := outside_plus_inside H
  refine ⟨H,x,hx,by omega,?_⟩
  intro B
  rw [←mem_fromMatroid_bases p (by decide) (by omega) B]
  change B∈bases P ↔ _
  rw [rank3_basis_shape P hH hG hrest B,hShape]

theorem rank3_optimum_unique {M N : Matroid E} (p : PavingInput M 3) (q : PavingInput N 3)
    (hn : 5≤Fintype.card E)
    (hm : (matroidBases M).card=(Fintype.card E-1)*(Fintype.card E-3))
    (hN : (matroidBases N).card=(Fintype.card E-1)*(Fintype.card E-3)) :
    ∃ σ : Equiv.Perm E,M.mapEquiv σ=N := by
  obtain ⟨H,x,hx,hH,hM⟩ := (rank3_optimum_structure p hn).2 hm
  obtain ⟨K,y,hy,hK,hN'⟩ := (rank3_optimum_structure q hn).2 hN
  obtain ⟨σ,hσ,hxy⟩ := map_pointed_finsets H K hx hy (hH.trans hK.symm)
  have ho : (outside H).map σ.toEmbedding=outside K := by
    rw [outside,Finset.map_sdiff,Finset.map_univ_equiv,hσ,outside]
  have hi : (insert x (outside H)).map σ.toEmbedding=insert y (outside K) := by
    rw [Finset.map_insert,ho,show σ.toEmbedding x=σ x by rfl,hxy]
  have compat (B : Finset E) :
      M.IsBase B ↔ N.IsBase (B.map σ.toEmbedding : Finset E) := by
    rw [hM B,hN',Finset.card_map,←hi,←hσ,Finset.map_subset_map,Finset.map_subset_map]
  refine ⟨σ,Matroid.ext_isBase (by simp [p.ground,q.ground]) ?_⟩
  intro B _
  let T := (Set.toFinite (σ.symm '' B)).toFinset
  have he : (T : Set E)=σ.symm '' B := Set.Finite.coe_toFinset _
  have he' : (T.map σ.toEmbedding : Set E)=B := by
    rw [Finset.coe_map]
    change σ '' (T : Set E)=B
    rw [he,Set.image_image]
    simp
  rw [Matroid.mapEquiv_isBase_iff,←he,←he']
  exact compat T

#print axioms rank3_optimum_structure
#print axioms rank3_optimum_unique
end KiwiLean.Wave49_1
