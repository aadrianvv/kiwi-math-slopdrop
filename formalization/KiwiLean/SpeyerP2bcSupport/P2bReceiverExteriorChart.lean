module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverMarkedBijection
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverLiftWeight
public import KiwiLean.SpeyerP2bcSupport.P2bAppendableBoolean

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E A : Type} [Fintype E] [Fintype A]

omit [Fintype E] [Fintype A] in
theorem saturated_comap_iff_image (R : Matroid A) (f : E ↪ A) (hf : R.E⊆range f)
    (W : Set E) :
    alwaysSaturated (R.comap f) W ↔ alwaysSaturated R (f '' W) := by
  have sj : f '' (f ⁻¹' R.E)=R.E := image_preimage_eq_of_subset hf
  have bm (B : Set E) : (R.comap f).IsBase B ↔ R.IsBase (f '' B) := by
    rw [comap_isBase_iff,sj,isBasis_ground_iff]
    exact ⟨fun h=>h.1,fun h=>⟨h,f.injective.injOn,fun x hx=>h.subset_ground (mem_image_of_mem _ hx)⟩⟩
  have bridge (B : Set E) :
      (R.comap f).IsBasis (B∩W) W ↔ R.IsBasis ((f '' B)∩(f '' W)) (f '' W) := by
    rw [comap_isBasis_iff, image_inter f.injective]
    exact ⟨fun h=>h.1,fun h=>⟨h,f.injective.injOn,inter_subset_right⟩⟩
  constructor
  · intro h
    refine ⟨?_,fun B hB=>?_⟩
    · rintro a ⟨x,hx,hxa⟩
      rw [←hxa]
      exact h.1 hx
    have e : f '' (f ⁻¹' B)=B := image_preimage_eq_of_subset (hB.subset_ground.trans hf)
    rw [←e]
    exact (bridge _).mp (h.2 _ ((bm _).mpr (e.symm ▸ hB)))
  · intro h
    have hw : W⊆(R.comap f).E := fun x hx=>h.1 (mem_image_of_mem _ hx)
    exact ⟨hw,fun B hB=>(bridge B).mpr (h.2 _ ((bm _).mp hB))⟩

theorem subsetMass_embedding (f : E ↪ A) (x : A→ℝ) (W : Set E) :
    subsetMass (x ∘ f) W=subsetMass x (f '' W) := by
  classical
  unfold subsetMass
  rw [←Finset.sum_filter,←Finset.sum_filter]
  have eq : ((Finset.univ : Finset E).filter (· ∈ W)).map f =
      (Finset.univ : Finset A).filter (· ∈ f '' W) := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [←eq,Finset.sum_map]
  rfl

omit [Fintype E] [Fintype A] in
theorem restrict_comap_eq (R : Matroid A) (f : E ↪ A) (W : Set E) :
    (R.comap f) ↾ W=(R ↾ (f '' W)).comap f := by
  apply Matroid.ext_indep
  · rw [restrict_ground_eq,comap_ground_eq,restrict_ground_eq,preimage_image_eq _ f.injective]
  · intro I _
    rw [restrict_indep_iff,comap_indep_iff,comap_indep_iff,restrict_indep_iff]
    simp only [f.injective.injOn, and_true]
    exact and_congr_right (fun _=>image_subset_image_iff f.injective |>.symm)

theorem exteriorChart_mass (L T : Matroid A) (d : Disjoint L.E T.E)
    {x : A→ℝ} (hx : x∈matroidBasePolytope (L.disjointSum T d))
    (f : E ↪ A) (hf : T.E⊆range f) (W : Set E) (hw : alwaysSaturated (T.comap f) W) :
    subsetMass (x ∘ f) W=zRank (T.comap f) W := by
  let Q := L.disjointSum T d
  let V := f '' W
  have H : alwaysSaturated T V := (saturated_comap_iff_image T f hf W).mp hw
  have rk : zRank (T.comap f) W = zRank T V := by rw [zRank,zRank,eRk_comap]
  rw [subsetMass_embedding,rk]
  apply basePolytope_mass_const_of_bases Q hx V
  intro B hB
  have hb : T.IsBase (B∩T.E) := (disjointSum_isBase_iff.mp hB).2.1
  have K := (zRank_eq_zCard_of_basis (H.2 _ hb)).symm
  rwa [inter_assoc,inter_eq_right.mpr H.1] at K

theorem alwaysSaturated_restrict_disjoint_right (L T : Matroid A) (d : Disjoint L.E T.E)
    (W : Set A) (hw : W⊆T.E) :
    alwaysSaturated (L.disjointSum T d) W ↔ alwaysSaturated T W := by
  have e : W∩T.E=W := inter_eq_left.mpr hw
  refine ⟨fun h=>e ▸ (saturated_disjointSum_parts L T d h).2,fun h=>?_⟩
  apply alwaysSaturated_disjointSum_of_parts L T d (hw.trans subset_union_right)
  · rw [Set.disjoint_iff_inter_eq_empty.mp (d.symm.mono_left hw)]
    exact alwaysSaturated_empty _
  · rwa [e]

#print axioms saturated_comap_iff_image
#print axioms subsetMass_embedding
end KiwiLean.Speyer.Structure.Penultimate
