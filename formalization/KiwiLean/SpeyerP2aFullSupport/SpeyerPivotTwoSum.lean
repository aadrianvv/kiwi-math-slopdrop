module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotMatroids

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem gluedSeries_ground (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) :
    (gluedSeries M N hM hN p q r hp hq).E=univ := by
  rw [gluedSeries,seriesJoin_ground,pivotMatLeft_ground M hM,pivotMatRight_ground N hN,pivot_index_range_union]

theorem gluedParallel_ground (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : M.IsNonloop p) (hq : N.IsNonloop q) :
    (gluedParallel M N hM hN p q r hp hq).E=univ := by
  rw [gluedParallel,parallelJoin_ground,pivotMatLeft_ground M hM,pivotMatRight_ground N hN,pivot_index_range_union]

theorem gluedSeries_nonloop (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) :
    (gluedSeries M N hM hN p q r hp hq).IsNonloop r := by
  obtain ⟨B,hB,hp'⟩ := hn.exists_mem_isBase
  obtain ⟨C,hC,hq'⟩ := exists_base_avoiding hq
  have H := (gluedSeries_bases M N hM hN p q r hp hq _).mpr ⟨B,C,hB,hC,fun h => hq' h.2,rfl⟩
  exact H.indep.isNonloop_of_mem (Or.inl ((pivotLeft_mem p r B).mpr hp'))

theorem gluedTwoSum_bases (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) (X : Set (Fin (m+n+1))) :
    ((gluedSeries M N hM hN p q r hp hq) ／ {r}).IsBase X ↔
      ∃ B C, M.IsBase B ∧ N.IsBase C ∧ (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C) ∧
        X=(pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C) \ {r} := by
  have hI := (gluedSeries_nonloop M N hM hN p q r hp hq hn).indep
  rw [hI.contract_isBase_iff]
  constructor
  · rintro ⟨hb,hd⟩
    rw [union_singleton] at hb
    obtain ⟨B,C,hB,hC,h,E⟩ := (gluedSeries_bases M N hM hN p q r hp hq _).mp hb
    have H : r∈pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C := E ▸ mem_insert _ _
    have h' : p∈B ∨ q∈C := by simpa only [mem_union,pivotLeft_mem,pivotRight_mem] using H
    exact ⟨B,C,hB,hC,h',h,by rw [←E,insert_sdiff_self_of_notMem (disjoint_singleton_right.mp hd)]⟩
  · rintro ⟨B,C,hB,hC,h',h,rfl⟩
    let B₀ := pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C
    have H : r∈B₀ := by simpa only [B₀,mem_union,pivotLeft_mem,pivotRight_mem] using h'
    have P : insert r (B₀ \ {r})=B₀ := by
      rw [insert_sdiff_singleton,insert_eq_of_mem H]
    refine ⟨?_,disjoint_sdiff_left⟩
    rw [union_singleton,P]
    exact (gluedSeries_bases M N hM hN p q r hp hq B₀).mpr ⟨B,C,hB,hC,h,rfl⟩

#print axioms gluedTwoSum_bases
end KiwiLean.Speyer.Structure
