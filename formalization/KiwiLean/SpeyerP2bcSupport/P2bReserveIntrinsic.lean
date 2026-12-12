module

public import KiwiLean.SpeyerP2bcSupport.P2bFullLossGroupWeights

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def intrinsicReserve (M : Matroid E) : ℝ :=
  rankTop (freeMarked (M.comap (Subtype.val : M.E→E)))

theorem intrinsicReserve_eq_chart {n : ℕ} (M : Matroid E)
    (f : Fin (n+1) ↪ E) (hf : range f=M.E)
    (hn : ∀ i∈M.E,M.IsNonloop i) :
    intrinsicReserve M=rankTop (addFreePoint (M.comap f)) := by
  let L := M.comap (Subtype.val : M.E→E)
  have gr : L.E=univ := by rw [comap_ground_eq]; exact Set.eq_univ_of_forall (fun i=>i.property)
  let a (i : Fin (n+1)) : M.E := ⟨f i,hf ▸ mem_range_self i⟩
  have ha : Function.Bijective a := by
    refine ⟨fun i j h=>f.injective (congrArg (fun z : M.E=>z.val) h),fun i=>?_⟩
    have H : i.val∈range f := hf.symm ▸ i.property
    obtain ⟨j,hj⟩ := H
    exact ⟨j,Subtype.ext hj⟩
  have hL (i : M.E) : L.IsNonloop i := by
    change (M.comap Subtype.val).IsNonloop i
    rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
    exact ⟨hn i.val i.property,Subtype.val_injective.injOn⟩
  have hj : 0<zRank L univ := by
    have H := zRank_mono L (subset_univ ({a 0} : Set M.E))
    have L' : zRank L ({a 0} : Set M.E)=1 := by simp [zRank,(hL (a 0)).eRk_eq]
    omega
  have H := reserve_freeMarked_chart L gr hL hj a ha
  have K : L.comap a=M.comap f := by
    change (M.comap Subtype.val).comap a=M.comap f
    apply Matroid.ext_indep
    · rw [comap_ground_eq,comap_ground_eq,comap_ground_eq,←preimage_comp]
      rfl
    intro I _
    rw [comap_indep_iff,comap_indep_iff,comap_indep_iff,image_image]
    change (M.Indep (f '' I) ∧ _) ∧ _ ↔ M.Indep (f '' I) ∧ _
    exact ⟨fun h=>⟨h.1.1,f.injective.injOn⟩,
      fun h=>⟨⟨h.1,Subtype.val_injective.injOn⟩,ha.1.injOn⟩⟩
  rw [K] at H
  exact H

theorem intrinsicReserve_nonnegative (M : Matroid E) :
    0 ≤ intrinsicReserve M := rankTop_nonneg _

#print axioms intrinsicReserve_eq_chart
end KiwiLean.Speyer.Structure.Cells
