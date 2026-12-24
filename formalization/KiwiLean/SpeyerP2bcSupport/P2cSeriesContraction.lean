module

public import KiwiLean.SpeyerP2bcSupport.P2cTwoSeparationFactors
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualSeriesParallel

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical Polynomial

variable {E : Type*} [Finite E]

theorem seriesJoin_contract_indep_partition (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p) (hs : (seriesJoin A B p h hA hB).IsNonloop p)
    {X Y : Set E} (hX : X⊆A.E\{p}) (hY : Y⊆B.E\{p}) :
    ((seriesJoin A B p h hA hB) ／ {p}).Indep (X∪Y) ↔
      (A.Indep (insert p X) ∧ B.Indep Y) ∨ (A.Indep X ∧ B.Indep (insert p Y)) := by
  let S := seriesJoin A B p h hA hB
  have hpX : p∉X := fun hh=>(hX hh).2 rfl
  have hpY : p∉Y := fun hh=>(hY hh).2 rfl
  rw [hs.contractElem_indep_iff, and_iff_right (by simp [hpX,hpY])]
  constructor
  · intro hn
    obtain ⟨W,hW,hsub⟩ := hn.exists_isBase_superset
    obtain ⟨U,V,hU,hV,hno,rfl⟩ := (seriesJoin_base A B p h hA hB W).mp hW
    have hu : X⊆U := by
      intro x hx
      rcases hsub (mem_insert_of_mem _ (mem_union_left Y hx)) with hxU | hxV
      · exact hxU
      · have H : x∈A.E∩B.E := ⟨(hX hx).1,hV.subset_ground hxV⟩
        rw [h] at H
        exact ((hX hx).2 H).elim
    have hv : Y⊆V := by
      intro x hx
      rcases hsub (mem_insert_of_mem _ (mem_union_right X hx)) with hxU | hxV
      · have H : x∈A.E∩B.E := ⟨hU.subset_ground hxU,(hY hx).1⟩
        rw [h] at H
        exact ((hY hx).2 H).elim
      · exact hxV
    rcases hsub (mem_insert p (X∪Y)) with hpu | hpv
    · exact .inl ⟨hU.indep.subset (insert_subset hpu hu),hV.indep.subset hv⟩
    · exact .inr ⟨hU.indep.subset hu,hV.indep.subset (insert_subset hpv hv)⟩
  · intro hh
    rcases hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · obtain ⟨U,hU,hUX⟩ := hx.exists_isBase_superset
      have hb : B.Spanning (B.E\{p}) := not_not.mp (mt isColoop_iff_sdiff_not_spanning.mpr hB)
      obtain ⟨V,hV,hYV,hVp⟩ := hy.exists_isBase_subset_spanning hb hY
      have H : S.IsBase (U∪V) := (seriesJoin_base A B p h hA hB _).mpr
        ⟨U,V,hU,hV,fun ee=>(hVp ee.2).2 rfl,rfl⟩
      exact H.indep.subset (by rw [←insert_union]; exact union_subset_union hUX hYV)
    · obtain ⟨V,hV,hVY⟩ := hy.exists_isBase_superset
      have ha : A.Spanning (A.E\{p}) := not_not.mp (mt isColoop_iff_sdiff_not_spanning.mpr hA)
      obtain ⟨U,hU,hXU,hUp⟩ := hx.exists_isBase_subset_spanning ha hX
      have H : S.IsBase (U∪V) := (seriesJoin_base A B p h hA hB _).mpr
        ⟨U,V,hU,hV,fun ee=>(hUp ee.1).2 rfl,rfl⟩
      exact H.indep.subset (by rw [←union_insert]; exact union_subset_union hXU hVY)

theorem seriesJoin_pivot_nonloop (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p) (hp : A.IsNonloop p) :
    (seriesJoin A B p h hA hB).IsNonloop p := by
  obtain ⟨X,hX,hXp⟩ := hp.indep.exists_isBase_superset
  have hxp : p∈X := hXp (mem_singleton p)
  obtain ⟨Y,hY,hyp⟩ := exists_base_avoiding hB
  have H := (seriesJoin_base A B p h hA hB _).mpr ⟨X,Y,hX,hY,fun hh=> hyp hh.2,rfl⟩
  exact H.indep.isNonloop_of_mem (mem_union_left Y hxp)

#print axioms seriesJoin_contract_indep_partition
end KiwiLean.Speyer.Structure.Cells
