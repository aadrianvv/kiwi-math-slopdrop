module

public import KiwiLean.SpeyerP2bcSupport.P2cContractionClasses

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators

variable {E : Type} [Fintype E]

theorem short_contraction_parallel_class_rank (M : Matroid E) {C : Set E} (hC : C⊆M.E)
    (hcsize : 2≤ C.ncard) (hM : RankIsConnected M) (hc : cleanGround M)
    (h2 : ∀ A B, ¬ProperTwoSeparation M A B)
    (hShort : ∀ J, (M ／ C).IsCircuit J→J.ncard≤2) {e : E} (he : (M ／ C).IsNonloop e) :
    let P := M ／ C
    let A := P.closure {e}\P.loops
    3≤ zRank M A ∧ zRank M (M.E\A)+1=zRank M M.E := by
  intro P A
  let B := P.E\A
  let V := M.E\A
  have H := short_circuits_parallel_cut P hShort he
  change zRank P A=1 ∧ zRank P A+zRank P B=zRank P P.E at H
  have hPG : P.E=M.E\C := contract_ground M C
  have ha : A⊆P.E := sdiff_subset.trans (P.closure_subset_ground _)
  have heA : e∈A := ⟨P.mem_closure_self e,(isNonloop_iff_notMem_loops he.mem_ground).mp he⟩
  have hva : A⊆M.E := ha.trans (hPG ▸ sdiff_subset)
  have hvC : C⊆V := fun i hi=>⟨hC hi,fun j=>(hPG ▸ ha j : i∈M.E\C).2 hi⟩
  have hb : B⊆M.E\C := hPG ▸ sdiff_subset
  have bU : B∪C=V := by
    ext x; constructor
    · rintro (hx|hx)
      · exact ⟨(hb hx).1,hx.2⟩
      · exact hvC hx
    · intro hx
      by_cases h : x∈C
      · exact Or.inr h
      · exact Or.inl ⟨hPG.symm ▸ (show x∈M.E\C from ⟨hx.1,h⟩),hx.2⟩
  have bV := zRank_contract_add M hC hb
  rw [bU] at bV
  have pV := zRank_contract_add M hC (hX:=(show P.E⊆M.E\C from hPG.subset))
  rw [hPG,sdiff_union_of_subset hC] at pV
  change zRank P P.E+zRank M C=zRank M M.E at pV
  have hV : zRank M V+1=zRank M M.E := by
    change zRank P B+zRank M C=zRank M V at bV
    omega
  refine ⟨?_,hV⟩
  have nv : 2≤ V.ncard := hcsize.trans (ncard_le_ncard hvC)
  have na : 2≤ A.ncard := by
    by_contra! h
    have q : {e}=A := Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr heA) (by rw [ncard_singleton]; omega)
    obtain ⟨K,hK,heK⟩ := exists_base_avoiding (hc e (hva heA)).2
    have hx : K⊆V := by
      intro i hi
      refine ⟨hK.subset_ground hi,?_⟩
      intro hg
      have hh : i=e := by simpa [←q] using hg
      exact heK (hh ▸ hi)
    have HR := zRank_mono M hx
    have hKr : zRank M K=zRank M M.E := by simp only [zRank,hK.eRk_eq_eRank,eRk_ground]
    omega
  have hd : Disjoint A V := disjoint_sdiff_right
  have hU : A∪V=M.E := by rw [union_comm]; exact sdiff_union_of_subset hva
  have hN : A.Nonempty := ⟨e,heA⟩
  have hN' : V.Nonempty := (ncard_pos (s:=V)).mp (by omega)
  have sub := zRank_submod M A V
  rw [hd.inter_eq,KiwiLean.Speyer.Penultimate.zRank_empty,zero_add,hU] at sub
  by_contra! h
  have r1 : zRank M A≠1 := fun q=> hM A V ⟨hN,hN',hd,hU,by omega⟩
  have r2 : zRank M A≠2 := fun q=> h2 A V ⟨hd,hU,na,nv,by omega⟩
  omega

#print axioms short_contraction_parallel_class_rank
end KiwiLean.Speyer.Structure.Cells
