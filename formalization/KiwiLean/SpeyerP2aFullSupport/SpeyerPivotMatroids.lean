module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotRays
public import KiwiLean.SpeyerP2aFullSupport.SpeyerJoinClean

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

def pivotMatLeft (M : Matroid (Fin (m+1))) (p : Fin (m+1)) (r : Fin (m+n+1)) :
    Matroid (Fin (m+n+1)) := M.mapEmbedding ⟨pivotIndexLeft p r,pivotIndexLeft_inj p r⟩

def pivotMatRight (N : Matroid (Fin (n+1))) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    Matroid (Fin (m+n+1)) := N.mapEmbedding ⟨pivotIndexRight q r,pivotIndexRight_inj q r⟩

theorem pivotMatLeft_ground (M : Matroid (Fin (m+1))) (hM : M.E=univ) (p : Fin (m+1))
    (r : Fin (m+n+1)) : (pivotMatLeft M p r).E=range (pivotIndexLeft p r) := by
  change pivotIndexLeft p r '' M.E = _
  rw [hM,image_univ]

theorem pivotMatRight_ground (N : Matroid (Fin (n+1))) (hN : N.E=univ) (q : Fin (n+1))
    (r : Fin (m+n+1)) : (pivotMatRight N q r).E=range (pivotIndexRight q r) := by
  change pivotIndexRight q r '' N.E = _
  rw [hN,image_univ]

theorem pivotMatLeft_base (M : Matroid (Fin (m+1))) (p : Fin (m+1)) (r : Fin (m+n+1))
    (U : Set (Fin (m+n+1))) :
    (pivotMatLeft M p r).IsBase U ↔ ∃ B, M.IsBase B ∧ U=pivotIndexLeft p r '' B := by
  constructor
  · intro H
    have H' := (mapEmbedding_isBase_iff.mp H)
    refine ⟨pivotIndexLeft p r ⁻¹' U,H'.1,?_⟩
    exact (image_preimage_eq_of_subset H'.2).symm
  · rintro ⟨B,hB,rfl⟩
    exact hB.mapEmbedding ⟨pivotIndexLeft p r,pivotIndexLeft_inj p r⟩

theorem pivotMatRight_base (N : Matroid (Fin (n+1))) (q : Fin (n+1)) (r : Fin (m+n+1))
    (V : Set (Fin (m+n+1))) :
    (pivotMatRight N q r).IsBase V ↔ ∃ C, N.IsBase C ∧ V=pivotIndexRight q r '' C := by
  constructor
  · intro H
    have H' := (mapEmbedding_isBase_iff.mp H)
    refine ⟨pivotIndexRight q r ⁻¹' V,H'.1,?_⟩
    exact (image_preimage_eq_of_subset H'.2).symm
  · rintro ⟨C,hC,rfl⟩
    exact hC.mapEmbedding ⟨pivotIndexRight q r,pivotIndexRight_inj q r⟩

theorem pivotLeft_mem (p : Fin (m+1)) (r : Fin (m+n+1)) (B : Set (Fin (m+1))) :
    r∈pivotIndexLeft p r '' B ↔ p∈B := by
  have K : pivotIndexLeft p r p∈pivotIndexLeft p r '' B ↔ p∈B := (pivotIndexLeft_inj p r).mem_set_image
  simpa only [pivotIndexLeft_at] using K

theorem pivotRight_mem (q : Fin (n+1)) (r : Fin (m+n+1)) (C : Set (Fin (n+1))) :
    r∈pivotIndexRight q r '' C ↔ q∈C := by
  have K : pivotIndexRight q r q∈pivotIndexRight q r '' C ↔ q∈C := (pivotIndexRight_inj q r).mem_set_image
  simpa only [pivotIndexRight_at] using K

theorem pivotMatLeft_notColoop (M : Matroid (Fin (m+1))) (p : Fin (m+1)) (r : Fin (m+n+1))
    (h : ¬M.IsColoop p) : ¬(pivotMatLeft M p r).IsColoop r := by
  obtain ⟨B,hB,hp⟩ := exists_base_avoiding h
  exact fun H => hp ((pivotLeft_mem p r B).mp (H.mem_of_isBase ((pivotMatLeft_base M p r _).mpr ⟨B,hB,rfl⟩)))

theorem pivotMatRight_notColoop (N : Matroid (Fin (n+1))) (q : Fin (n+1)) (r : Fin (m+n+1))
    (h : ¬N.IsColoop q) : ¬(pivotMatRight N q r).IsColoop r := by
  obtain ⟨C,hC,hq⟩ := exists_base_avoiding h
  exact fun H => hq ((pivotRight_mem q r C).mp (H.mem_of_isBase ((pivotMatRight_base N q r _).mpr ⟨C,hC,rfl⟩)))

theorem pivotMatLeft_nonloop (M : Matroid (Fin (m+1))) (p : Fin (m+1)) (r : Fin (m+n+1))
    (h : M.IsNonloop p) : (pivotMatLeft M p r).IsNonloop r := by
  obtain ⟨B,hB,hp⟩ := h.exists_mem_isBase
  exact ((pivotMatLeft_base M p r _).mpr ⟨B,hB,rfl⟩).indep.isNonloop_of_mem ((pivotLeft_mem p r B).mpr hp)

theorem pivotMatRight_nonloop (N : Matroid (Fin (n+1))) (q : Fin (n+1)) (r : Fin (m+n+1))
    (h : N.IsNonloop q) : (pivotMatRight N q r).IsNonloop r := by
  obtain ⟨C,hC,hq⟩ := h.exists_mem_isBase
  exact ((pivotMatRight_base N q r _).mpr ⟨C,hC,rfl⟩).indep.isNonloop_of_mem ((pivotRight_mem q r C).mpr hq)

theorem pivotMat_inter (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    (pivotMatLeft M p r).E ∩ (pivotMatRight N q r).E = {r} := by
  rw [pivotMatLeft_ground M hM,pivotMatRight_ground N hN,pivot_index_range_inter]

noncomputable def gluedSeries (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) :=
  seriesJoin (pivotMatLeft M p r) (pivotMatRight N q r) r (pivotMat_inter M N hM hN p q r)
    (pivotMatLeft_notColoop M p r hp) (pivotMatRight_notColoop N q r hq)

noncomputable def gluedParallel (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : M.IsNonloop p) (hq : N.IsNonloop q) :=
  parallelJoin (pivotMatLeft M p r) (pivotMatRight N q r) r (pivotMat_inter M N hM hN p q r)
    (pivotMatLeft_nonloop M p r hp) (pivotMatRight_nonloop N q r hq)

theorem gluedSeries_bases (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (X : Set (Fin (m+n+1))) :
    (gluedSeries M N hM hN p q r hp hq).IsBase X ↔
      ∃ B C, M.IsBase B ∧ N.IsBase C ∧ ¬(p∈B ∧ q∈C) ∧ X=pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C := by
  unfold gluedSeries
  rw [seriesJoin_base]
  unfold seriesBaseFamily
  simp_rw [pivotMatLeft_base,pivotMatRight_base]
  constructor
  · rintro ⟨_,_,⟨B,hB,rfl⟩,⟨C,hC,rfl⟩,h,rfl⟩
    exact ⟨B,C,hB,hC,by simpa only [pivotLeft_mem,pivotRight_mem] using h,rfl⟩
  · rintro ⟨B,C,hB,hC,h,rfl⟩
    exact ⟨_,_,⟨B,hB,rfl⟩,⟨C,hC,rfl⟩,by simpa only [pivotLeft_mem,pivotRight_mem] using h,rfl⟩

theorem gluedParallel_bases (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : M.IsNonloop p) (hq : N.IsNonloop q) (X : Set (Fin (m+n+1))) :
    (gluedParallel M N hM hN p q r hp hq).IsBase X ↔
      ∃ B C, M.IsBase B ∧ N.IsBase C ∧ (p∈B ∨ q∈C) ∧
        X=parallelMerge r (pivotIndexLeft p r '' B) (pivotIndexRight q r '' C) := by
  unfold gluedParallel
  rw [parallelJoin_base]
  simp_rw [pivotMatLeft_base,pivotMatRight_base]
  constructor
  · rintro ⟨_,_,⟨B,hB,rfl⟩,⟨C,hC,rfl⟩,h,rfl⟩
    exact ⟨B,C,hB,hC,by simpa only [pivotLeft_mem,pivotRight_mem] using h,rfl⟩
  · rintro ⟨B,C,hB,hC,h,rfl⟩
    exact ⟨_,_,⟨B,hB,rfl⟩,⟨C,hC,rfl⟩,by simpa only [pivotLeft_mem,pivotRight_mem] using h,rfl⟩

#print axioms gluedSeries_bases
#print axioms gluedParallel_bases
end KiwiLean.Speyer.Structure
