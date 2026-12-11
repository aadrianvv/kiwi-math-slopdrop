module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesBasis
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotHIdentity

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

theorem series_split_actual {M : Matroid E} {e : E} {A B : Set E}
    (he : e ∈ M.E) (hc : RankIsConnected M)
    (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) :
    let L := M ／ B
    let R := M ／ A
    ∃ (H : L.E ∩ R.E = {e}) (hl : ¬L.IsColoop e) (hr : ¬R.IsColoop e),
      M = seriesJoin L R e H hl hr := by
  intro L R
  have ha := contract_split_side_ground he h
  have hb := contract_split_side_ground he (rankSplit_swap h)
  have heA : e ∉ A := by
    intro H
    have Q : e∈A∪B := Or.inl H
    rw [h.2.2.2.1] at Q
    exact Q.2 rfl
  have heB : e ∉ B := by
    intro H
    have Q : e∈A∪B := Or.inr H
    rw [h.2.2.2.1] at Q
    exact Q.2 rfl
  have H : L.E ∩ R.E = {e} := by
    change (M ／ B).E ∩ (M ／ A).E = _
    rw [ha,hb]
    ext i
    by_cases H : i=e
    · simp [H]
    · simp only [mem_inter_iff,mem_insert_iff,H,false_or,mem_singleton_iff,iff_false]
      exact fun Q => disjoint_left.mp h.2.2.1 Q.1 Q.2
  refine ⟨H,(split_side_pivot_neither he hc h htop).2,
    (split_side_pivot_neither he hc (rankSplit_swap h) htop).2,?_⟩
  apply Matroid.ext_isBase
  · rw [seriesJoin_ground]
    change M.E = (M ／ B).E ∪ (M ／ A).E
    rw [ha,hb,←insert_union_distrib, h.2.2.2.1]
    ext i
    by_cases H : i=e <;> simp [H,he]
  · intro X _
    rw [seriesJoin_base, series_split_bases he h htop]
    constructor
    · rintro ⟨I,hi,J,hj,Q⟩
      rcases Q with ⟨hI,hJ,hX⟩ | ⟨hI,hJ,hX⟩ | ⟨hI,hJ,hX⟩
      · exact ⟨I,J,hI,hJ,fun H => heA (hi H.1),hX⟩
      · exact ⟨insert e I,J,hI,hJ,fun H => heB (hj H.2),hX⟩
      · exact ⟨I,insert e J,hI,hJ,fun H => heA (hi H.1),hX⟩
    · rintro ⟨I,J,hI,hJ,hh,rfl⟩
      have hIa : I \ {e} ⊆ A := by
        intro x hx
        have K := hI.subset_ground hx.1
        rw [ha] at K
        exact (mem_insert_iff.mp K).resolve_left hx.2
      have hJb : J \ {e} ⊆ B := by
        intro x hx
        have K := hJ.subset_ground hx.1
        rw [hb] at K
        exact (mem_insert_iff.mp K).resolve_left hx.2
      refine ⟨I \ {e},hIa,J \ {e},hJb,?_⟩
      by_cases hi : e∈I
      · have hj : e∉J := fun H => hh ⟨hi,H⟩
        rw [insert_sdiff_singleton,insert_eq_of_mem hi,sdiff_singleton_eq_self hj]
        exact Or.inr (Or.inl ⟨hI,hJ,rfl⟩)
      · rw [sdiff_singleton_eq_self hi]
        by_cases hj : e∈J
        · rw [insert_sdiff_singleton,insert_eq_of_mem hj]
          exact Or.inr (Or.inr ⟨hI,hJ,rfl⟩)
        · rw [sdiff_singleton_eq_self hj]
          exact Or.inl ⟨hI,hJ,rfl⟩

#print axioms series_split_actual
end KiwiLean.Speyer.Structure
