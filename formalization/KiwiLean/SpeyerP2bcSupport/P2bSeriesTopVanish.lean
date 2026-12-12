module

public import KiwiLean.SpeyerP2bcSupport.P2bSeriesFaceMatroid
public import KiwiLean.SpeyerP2bcSupport.P2cSeriesContraction
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualSeriesParallel

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

variable {E : Type*} [Finite E]

theorem seriesJoin_contract_clean_of_clean_factors (L R : Matroid E) (p : E)
    (hi : L.E∩R.E={p}) (hl : ¬L.IsColoop p) (hr : ¬R.IsColoop p)
    (cl : cleanGround L) (cr : cleanGround R) :
    cleanGround ((seriesJoin L R p hi hl hr) ／ {p}) := by
  let S := seriesJoin L R p hi hl hr
  have plr : p∈L.E∩R.E := hi ▸ mem_singleton p
  have cpL := (cl p plr.1).1
  have cpR := (cr p plr.2).1
  have cp := Cells.seriesJoin_pivot_nonloop L R p hi hl hr cpL
  have cs : cleanGround S := seriesJoin_clean L R p hi cl cr hl hr
  intro i hi'
  have ig : i∈S.E\{p} := hi'
  have inp : i≠p := fun h=>ig.2 (mem_singleton_iff.mpr h)
  constructor
  · have pairL (A B : Matroid E) (h : A.E∩B.E={p})
          (ha : ¬A.IsColoop p) (hb : ¬B.IsColoop p)
          (ca : A.IsNonloop i) (cb : B.IsNonloop p) :
          (seriesJoin A B p h ha hb).Indep (insert p ({i}:Set E)) := by
      obtain ⟨U,hU,iu⟩ := ca.exists_mem_isBase
      by_cases pu : p∈U
      · obtain ⟨V,hV,pv⟩ := exists_base_avoiding hb
        have I := (seriesJoin_base A B p h ha hb _).mpr ⟨U,V,hU,hV,fun t=>pv t.2,rfl⟩
        exact I.indep.subset (insert_subset (mem_union_left _ pu) (singleton_subset_iff.mpr (mem_union_left _ iu)))
      · obtain ⟨V,hV,pv⟩ := cb.exists_mem_isBase
        have I := (seriesJoin_base A B p h ha hb _).mpr ⟨U,V,hU,hV,fun t=>pu t.1,rfl⟩
        exact I.indep.subset (insert_subset (mem_union_right _ pv) (singleton_subset_iff.mpr (mem_union_left _ iu)))
    have mem : i ∈ L.E ∪ R.E := by
      have g : S.E=L.E∪R.E := seriesJoin_ground _ _ _ _ _ _
      exact g ▸ ig.1
    have I : S.Indep (insert p ({i}:Set E)) := by
      rcases mem with h|h
      · exact pairL L R hi hl hr (cl i h).1 cpR
      · have eq := seriesJoin_swap L R p hi hl hr
        rw [show S=seriesJoin R L p _ hr hl from eq]
        exact pairL R L (by rwa [inter_comm]) hr hl (cr i h).1 cpL
    exact (cp.contractElem_indep_iff.mpr ⟨by simpa using inp.symm,I⟩).isNonloop
  · intro h
    have K := h.dual_isLoop
    rw [dual_contract] at K
    have H := (delete_isLoop_iff.mp K).1
    exact (cs i ig.1).2 ((dual_isLoop_iff_isColoop.mp H))

theorem seriesJoin_top_vanish_of_clean_factors (L R : Matroid E) (p : E)
    (hi : L.E∩R.E={p}) (hl : ¬L.IsColoop p) (hr : ¬R.IsColoop p)
    (cl : cleanGround L) (cr : cleanGround R) :
    Cells.rankTop (seriesJoin L R p hi hl hr)=0 := by
  let S := seriesJoin L R p hi hl hr
  let K := S ／ ({p}:Set E)
  have plr : p∈L.E∩R.E := hi ▸ mem_singleton p
  have ps : p∈S.E := mem_union_left _ plr.1
  have pn : S.IsNonloop p := Cells.seriesJoin_pivot_nonloop L R p hi hl hr (cl p plr.1).1
  have cK : cleanGround K := seriesJoin_contract_clean_of_clean_factors L R p hi hl hr cl cr
  have cs : cleanGround S := seriesJoin_clean L R p hi cl cr hl hr
  let A := L.E\{p}
  let B := R.E\{p}
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy=>?_
    have h : x∈L.E∩R.E := ⟨hx.1,hy.1⟩
    rw [hi] at h
    exact hx.2 h
  have hol : 2≤L.E.ncard := cleanGround_size_two cl ⟨p,plr.1⟩
  have hor : 2≤R.E.ncard := cleanGround_size_two cr ⟨p,plr.2⟩
  have a1 : 1≤A.ncard := by have H := ncard_sdiff_singleton_add_one plr.1; dsimp [A]; omega
  have b1 : 1≤B.ncard := by have H := ncard_sdiff_singleton_add_one plr.2; dsimp [B]; omega
  obtain ⟨a,ha,haA⟩ := finite_set_chart A
  obtain ⟨b,hb,hbB⟩ := finite_set_chart B
  let f := jointChart p a b
  have inj := jointChart_inj p a b ha hb (by rw [haA,hbB]; exact dis)
    (haA.symm ▸ (fun h => h.2 rfl : p∉A)) (hbB.symm ▸ (fun h => h.2 rfl : p∉B))
  have fa : L.E=range (f ∘ pivotIndexLeft 0 0) := by
    rw [jointChart_left,chart_range_cases,haA]
    unfold A
    rw [insert_sdiff_singleton,insert_eq_of_mem plr.1]
  have fb : R.E=range (f ∘ pivotIndexRight 0 0) := by
    rw [jointChart_right,chart_range_cases,hbB]
    unfold B
    rw [insert_sdiff_singleton,insert_eq_of_mem plr.2]
  have H := actual_seriesH_chart L R f inj 0 0 0 fa fb hi hl hr a1 b1 cl cr cK
  change actualH S=actualH K at H
  have nke : K.E.Nonempty := by
    have ane : A.Nonempty := (Set.ncard_pos (s:=A)).mp (by omega)
    obtain ⟨e,he⟩ := ane
    exact ⟨e,mem_union_left R.E he.1,he.2⟩
  have rk : K.eRank.toNat<S.eRank.toNat := by
    have H := zRank_contract_add S (singleton_subset_iff.mpr ps)
      (show K.E⊆S.E\{p} from subset_rfl)
    rw [show K.E∪{p}=S.E from sdiff_union_of_subset (singleton_subset_iff.mpr ps)] at H
    have P : zRank S {p}=1 := by unfold zRank; rw [pn.eRk_eq]; rfl
    change zRank K K.E+zRank S {p}=zRank S S.E at H
    rw [P] at H
    unfold zRank at H
    rw [eRk_ground,eRk_ground] at H
    omega
  have Z := Cells.actualG_coeff_zero_above_rank K rk
  rw [actualG,ite_eq_right nke.ne_empty,ite_eq_left cK,gFromH_coeff] at Z
  have ZH : (actualH K).coeff S.eRank.toNat=0 :=
    (mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ (by norm_num))
  change (actualG S).coeff S.eRank.toNat=0
  rw [actualG,ite_eq_right (show S.E.Nonempty from ⟨p,ps⟩).ne_empty,
    ite_eq_left cs,gFromH_coeff,H,ZH,mul_zero]

#print axioms seriesJoin_top_vanish_of_clean_factors
#print axioms seriesJoin_contract_clean_of_clean_factors
end KiwiLean.Speyer.Structure.Penultimate
