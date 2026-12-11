module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesActualBases

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

theorem series_clean_factor_left (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hp : A.IsNonloop p) (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p)
    (H : cleanGround (seriesJoin A B p h hA hB)) :
    cleanGround A := by
  intro i hi
  by_cases e : i=p
  · subst i
    exact ⟨hp,hA⟩
  have hb : i ∉ B.E := by
    intro q
    have Q : i∈A.E ∩ B.E := ⟨hi,q⟩
    rw [h] at Q
    exact e Q
  have hs : i∈(seriesJoin A B p h hA hB).E := by rw [seriesJoin_ground]; exact Or.inl hi
  obtain ⟨X,hX,hiX⟩ := (H i hs).1.exists_mem_isBase
  obtain ⟨Y,Z,hY,hZ,_,rfl⟩ := (seriesJoin_base _ _ _ _ _ _ _).mp hX
  refine ⟨hY.indep.isNonloop_of_mem (hiX.resolve_right (fun k => hb (hZ.subset_ground k))),?_⟩
  intro C
  obtain ⟨X,hX,hiX⟩ := exists_base_avoiding (H i hs).2
  obtain ⟨W,V,hW,_,_,rfl⟩ := (seriesJoin_base _ _ _ _ _ _ _).mp hX
  exact hiX (Or.inl (C.mem_of_isBase hW))

theorem series_clean_factors (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hp : A.IsNonloop p) (hq : B.IsNonloop p) (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p)
    (H : cleanGround (seriesJoin A B p h hA hB)) :
    cleanGround A ∧ cleanGround B := by
  refine ⟨series_clean_factor_left A B p h hp hA hB H,?_⟩
  rw [seriesJoin_swap] at H
  exact series_clean_factor_left B A p ((inter_comm _ _).trans h) hq hB hA H

theorem clean_mapEmbedding {α β : Type*} [Finite α] [Finite β] (M : Matroid α)
    (f : α ↪ β) (hM : cleanGround M) : cleanGround (M.mapEmbedding f) := by
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨B,hB,hBi⟩ := (hM i hi).1.exists_mem_isBase
  obtain ⟨C,hC,hCi⟩ := exists_base_avoiding (hM i hi).2
  exact ⟨(hB.mapEmbedding f).indep.isNonloop_of_mem ⟨i,hBi,rfl⟩,
    fun H => hCi (f.injective.mem_set_image.mp (H.mem_of_isBase (hC.mapEmbedding f)))⟩

#print axioms series_clean_factors
#print axioms clean_mapEmbedding
end KiwiLean.Speyer.Structure
