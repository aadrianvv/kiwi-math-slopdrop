module

public import KiwiLean.SpeyerP2bcSupport.P2cSmallContractionFinal

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]

theorem short_circuits_parallel_cut (P : Matroid E)
    (h : ∀ J, P.IsCircuit J→J.ncard≤2) {e : E} (he : P.IsNonloop e) :
    let A := P.closure {e}\P.loops
    let B := P.E\A
    zRank P A=1 ∧ zRank P A+zRank P B=zRank P P.E := by
  intro A B
  have ha : A⊆P.E := sdiff_subset.trans (P.closure_subset_ground _)
  have heA : e∈A := ⟨P.mem_closure_self e,(isNonloop_iff_notMem_loops he.mem_ground).mp he⟩
  have h1 : zRank P ({e}:Set E)=1 := by simp [zRank,he.eRk_eq]
  have hA1 : zRank P A=1 := by
    have H := zRank_mono P (singleton_subset_iff.mpr heA)
    have J := zRank_mono P (sdiff_subset : A⊆P.closure {e})
    change zRank P A≤ zRank P (P.closure {e}) at J
    have k : zRank P (P.closure {e})=1 := by simp [zRank,he.eRk_eq]
    omega
  by_cases hb : B.Nonempty
  · have H : RankSplit (zRank P) P.E A B := by
      apply rankSplit_of_no_crossing_circuit (show A.Nonempty from ⟨e,heA⟩) hb
        disjoint_sdiff_right (by rw [union_comm,sdiff_union_of_subset ha])
      intro J hJ
      by_cases hj : (J∩A).Nonempty
      · obtain ⟨x,hxJ,hxA⟩ := hj
        have hx := (isNonloop_iff_notMem_loops (ha hxA)).mpr hxA.2
        left
        intro y hy
        by_cases hyx : y=x
        · exact hyx.symm ▸ hxA
        have hxy : ({x,y}:Set E)⊆J := pair_subset hxJ hy
        have hEq : J={x,y} := (Set.eq_of_subset_of_ncard_le hxy (by simpa [ncard_pair (Ne.symm hyx)] using h J hJ)).symm
        have hpair : P.IsCircuit {x,y} := hEq ▸ hJ
        have H₀ := (hx.closure_eq_closure_iff_isCircuit_of_ne (Ne.symm hyx)).mpr hpair
        have H₁ := hx.closure_eq_of_mem_closure hxA.1
        have hyG := hJ.subset_ground hy
        have hyNL : P.IsNonloop y := by
          apply indep_singleton.mp
          exact hpair.ssubset_indep ((singleton_subset_iff.mpr (by simp)).ssubset_of_ne (by
            intro eq
            have hh : x∈({y}:Set E) := eq.symm ▸ (by simp)
            exact (Ne.symm hyx) (by simpa using hh)))
        exact ⟨(H₀.symm.trans H₁) ▸ P.mem_closure_self y,
          (isNonloop_iff_notMem_loops hyG).mp hyNL⟩
      · exact Or.inr (fun y hy=>⟨hJ.subset_ground hy,fun hyA=> hj ⟨y,hy,hyA⟩⟩)
    exact ⟨hA1,H.2.2.2.2⟩
  · have hb' := not_nonempty_iff_eq_empty.mp hb
    have H : A=P.E := subset_antisymm ha (by intro i hi; by_contra q; have x : i∈B := ⟨hi,q⟩; rw [hb'] at x; exact x)
    exact ⟨hA1,by rw [hb',KiwiLean.Speyer.Penultimate.zRank_empty,add_zero,H]⟩

#print axioms short_circuits_parallel_cut
end KiwiLean.Speyer.Structure.Cells
