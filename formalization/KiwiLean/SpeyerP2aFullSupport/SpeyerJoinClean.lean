module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerParallelBases
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualDual

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

theorem seriesJoin_swap (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : ¬A.IsColoop p) (hB : ¬B.IsColoop p) :
    seriesJoin A B p h hA hB = seriesJoin B A p ((inter_comm _ _).trans h) hB hA := by
  apply Matroid.ext_isBase
  · simp [union_comm]
  · intro X _
    exact seriesBaseFamily_swap A B p X

theorem seriesJoin_clean_left (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : cleanGround A) (hnA : ¬A.IsColoop p) (hnB : ¬B.IsColoop p)
    {i : E} (hi : i∈A.E) :
    (seriesJoin A B p h hnA hnB).IsNonloop i ∧ ¬(seriesJoin A B p h hnA hnB).IsColoop i := by
  obtain ⟨Y,hY,hyp⟩ := exists_base_avoiding hnB
  have iy : i∉Y := fun hy => by
    have H : i∈A.E∩B.E := ⟨hi,hY.subset_ground hy⟩
    rw [h,mem_singleton_iff] at H
    exact hyp (H ▸ hy)
  refine ⟨?_,?_⟩
  · obtain ⟨X,hX,hx⟩ := (hA i hi).1.exists_mem_isBase
    have HS : (seriesJoin A B p h hnA hnB).IsBase (X∪Y) :=
      (seriesJoin_base _ _ _ _ _ _ _).mpr ⟨X,Y,hX,hY,fun H => hyp H.2,rfl⟩
    exact HS.indep.isNonloop_of_mem (Or.inl hx)
  · intro H
    obtain ⟨X,hX,hx⟩ := exists_base_avoiding (hA i hi).2
    have HS : (seriesJoin A B p h hnA hnB).IsBase (X∪Y) :=
      (seriesJoin_base _ _ _ _ _ _ _).mpr ⟨X,Y,hX,hY,fun H => hyp H.2,rfl⟩
    exact (H.mem_of_isBase HS).elim hx iy

theorem seriesJoin_clean (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : cleanGround A) (hB : cleanGround B) (hnA : ¬A.IsColoop p) (hnB : ¬B.IsColoop p) :
    cleanGround (seriesJoin A B p h hnA hnB) := by
  intro i hi
  rw [seriesJoin_ground] at hi
  rcases hi with hi | hi
  · exact seriesJoin_clean_left A B p h hA hnA hnB hi
  · rw [seriesJoin_swap]
    exact seriesJoin_clean_left B A p ((inter_comm _ _).trans h) hB hnB hnA hi

theorem parallelJoin_clean (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : cleanGround A) (hB : cleanGround B) (hnA : A.IsNonloop p) (hnB : B.IsNonloop p) :
    cleanGround (parallelJoin A B p h hnA hnB) := by
  unfold parallelJoin
  apply cleanGround_dual
  exact seriesJoin_clean _ _ _ _ (cleanGround_dual hA) (cleanGround_dual hB) _ _

#print axioms parallelJoin_clean
end KiwiLean.Speyer.Structure
