module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalComponentSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem clean_disjointSum_of_factors (L R : Matroid E) (hd : Disjoint L.E R.E)
    (hL : cleanGround L) (hR : cleanGround R) : cleanGround (L.disjointSum R hd) := by
  intro i hi
  rw [disjointSum_ground_eq] at hi
  rcases hi with hi|hi
  · have H := hL i hi
    obtain ⟨A,hA,hAi⟩ := H.1.exists_mem_isBase
    obtain ⟨B,hB⟩ := R.exists_isBase
    refine ⟨(base_disjointSum_union_explicit L R hd hA hB).indep.isNonloop_of_mem
      (mem_union_left _ hAi),fun h=>H.2 ((isColoop_iff_forall_mem_isBase).mpr ?_)⟩
    intro U hU
    have H' := h.mem_of_isBase (base_disjointSum_union_explicit L R hd hU hB)
    exact H'.resolve_right (fun k=>(Set.disjoint_left.mp hd hi (hB.subset_ground k)))
  · have H := hR i hi
    obtain ⟨B,hB,hBi⟩ := H.1.exists_mem_isBase
    obtain ⟨A,hA⟩ := L.exists_isBase
    refine ⟨(base_disjointSum_union_explicit L R hd hA hB).indep.isNonloop_of_mem
      (mem_union_right _ hBi),fun h=>H.2 ((isColoop_iff_forall_mem_isBase).mpr ?_)⟩
    intro U hU
    have H' := h.mem_of_isBase (base_disjointSum_union_explicit L R hd hA hU)
    exact H'.resolve_left (fun k=>(Set.disjoint_left.mp hd (hA.subset_ground k) hi))

theorem signedRankTop_rankSplit_all (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) :
    signedRankTop M=signedRankTop (M ↾ A)*signedRankTop (M ↾ B) := by
  by_cases hc : cleanGround M
  · exact signedRankTop_rankSplit M h hc
  · have nM : M.E≠∅ := (h.1.mono (h.2.2.2.1 ▸ subset_union_left)).ne_empty
    have H : ¬ cleanGround (M ↾ A) ∨ ¬ cleanGround (M ↾ B) := by
      by_contra! hC
      apply hc
      rw [rankSplit_eq_disjointSum h]
      exact clean_disjointSum_of_factors _ _ _ hC.1 hC.2
    have nA : A≠∅ := h.1.ne_empty
    have nB : B≠∅ := h.2.1.ne_empty
    rcases H with H|H <;> simp [signedRankTop,rankTop,actualG,nM,nA,nB,hc,H]

theorem signedRankTop_fullLoss_group (M : Matroid E) {B H X : Set E}
    (hX : FullLoss M B H X) (hB : B.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E) :
    signedRankTop (M ／ X) = signedRankTop ((M ↾ H) ／ X)*signedRankTop (M ／ H) := by
  let Q := M ／ X
  have em : (M ／ H).E=B := by
    rw [contract_ground,←hE]
    ext x; have K := (Set.disjoint_left.mp hd) (a:=x); simp only [mem_sdiff,mem_union]; tauto
  have eqU : (H\X)∪B=Q.E := by
    change (H\X)∪B=(M ／ X).E
    rw [contract_ground,←hE]
    ext x; have H := @hX.1 x; have K := (Set.disjoint_left.mp hd) (a:=x)
    simp only [mem_sdiff,mem_union]; tauto
  have l : (M ↾ H) ／ X=Q ↾ (H\X) := restrict_contract_eq_contract_restrict M hX.1
  have r : M ／ H=Q ↾ B := by
    apply matroid_eq_of_zRanks (em.trans restrict_ground_eq.symm)
    intro Y hY
    have H := fullLoss_exterior_contraction_ranks M hX (em ▸ hY) hd hE
    have eq : zRank (Q ↾ B) Y=zRank Q Y := by
      simp only [zRank,Q.restrict_eRk_eq (em ▸ hY)]
    rw [eq]
    exact H.symm
  by_cases h : (H\X).Nonempty
  · have hs : RankSplit (zRank Q) Q.E (H\X) B :=
      ⟨h,hB,hd.mono_left sdiff_subset,eqU,fullLoss_complement_rank_add M hX hd hE⟩
    rw [l,r,signedRankTop_rankSplit_all Q hs]
  · have K : H\X=∅ := Set.not_nonempty_iff_eq_empty.mp h
    have XX : X=H := hX.1.antisymm (sdiff_eq_empty.mp K)
    subst X
    have G : ((M ↾ H) ／ H).E=∅ := by rw [contract_ground,restrict_ground_eq,sdiff_self]
    let J := (M ↾ H) ／ H
    have gg : J.E=∅ := G
    have e : IsEmpty J.E := by rw [gg]; infer_instance
    let : IsEmpty J.E := e
    have Kc : circuitComponentCount J=0 := by
      unfold circuitComponentCount
      exact Nat.card_of_isEmpty
    have p : signedRankTop J=1 := by
      rw [signedRankTop,Kc,rankTop,actualG,ite_eq_left gg,eRank_def,gg]
      simp
    rw [p,one_mul]

#print axioms signedRankTop_fullLoss_group
end KiwiLean.Speyer.Structure.Cells
