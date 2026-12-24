module

public import KiwiLean.SpeyerP2bcSupport.P2bPositiveRayReverse

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def intrinsicRayTerm (M : Matroid E) (I J F : Set E) : ℝ :=
  intrinsicReserve (M ↾ F) *((2*zRank M F-zCard (I∩F)-zCard (J∩F):ℤ):ℝ)*(-signedRankTop (M ／ F))

theorem intrinsicRayTerm_nonzero_data (M : Matroid E) {I J F : Set E}
    (hi : M.IsBase I) (hj : M.IsBase J) (hd : Disjoint I J) (hf : F⊆M.E)
    (h : intrinsicRayTerm M I J F≠0) :
    intrinsicReserve (M ↾ F)≠0 ∧ rankTop (M ／ F)≠0 ∧
      0 < zCard (M ／ F).E-2*zRank (M ／ F) (M ／ F).E := by
  have K : intrinsicReserve (M ↾ F)≠0 := by
    intro eq
    exact h (by simp [intrinsicRayTerm,eq])
  have H : rankTop (M ／ F)≠0 := by
    intro eq
    exact h (by simp [intrinsicRayTerm,signedRankTop,eq])
  have b : 2*zRank M F-zCard (I∩F)-zCard (J∩F)≠0 := by
    intro eq
    exact h (by unfold intrinsicRayTerm; rw [eq]; simp)
  have br := packed_deficit_bracket_nonneg M (F:=F) hi hj
  have br' := packed_deficit_bracket_le_terminal_excess M hi hj hd hf
  exact ⟨K,H,by omega⟩

theorem packed_signed_flats_equal_grouped (M : Matroid E) (hc : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) {I J : Set E} (hi : M.IsBase I) (hj : M.IsBase J) (hd : Disjoint I J) :
    let _ := Fintype.ofFinite (Set E)
    (∑ F : Set E, if F.Nonempty ∧ F⊂M.E ∧ M.IsFlat F then intrinsicRayTerm M I J F else 0) =
      ∑ H : Set E, if PositiveRayGroup M H then
        intrinsicReserve (M ↾ H)*(-signedRankTop (M ／ H))*
          tightReceiverWeight M (M.E\H) H (M.E\(I∪J)) else 0 := by
  intro inst
  let : Fintype (Set E) := inst
  let wt := intrinsicRayTerm M I J
  let R := M.E\(I∪J)
  let valid (F : Set E) := F.Nonempty ∧ F⊂M.E ∧ M.IsFlat F
  let A := positiveRayAnchor M
  have formal (F H : Set E) (h : wt F≠0) :
      valid F ∧ A F=H ↔ PositiveRayGroup M H ∧ TightFullLoss M (M.E\H) H F := by
    constructor
    · rintro ⟨⟨hne,hsub,hflat⟩,e⟩
      obtain ⟨hr,ht,hex⟩ := intrinsicRayTerm_nonzero_data M hi hj hd hsub.subset h
      have G := positiveRayAnchor_valid M hc hn hne hsub ht hr hex
      exact e ▸ G
    · rintro ⟨hG,ht⟩
      have sf : F⊂M.E := (ht.2.1.1.trans hG.2.1.subset).ssubset_of_ne
        (fun e=>hG.2.1.ne (hG.2.1.subset.antisymm (e ▸ ht.2.1.1)))
      obtain ⟨_,hT,_⟩ := intrinsicRayTerm_nonzero_data M hi hj hd sf.subset h
      have nQ : (M ／ F).E.Nonempty := by
        obtain ⟨x,hx,hnot⟩ := Set.exists_of_ssubset sf
        exact ⟨x,hx,hnot⟩
      have clean : cleanGround (M ／ F) := by
        by_contra hn
        exact hT (by simp [rankTop,actualG,show M.E\F≠∅ from nQ.ne_empty,hn])
      exact ⟨⟨ht.1,sf,flat_of_contract_nonloops M sf.subset (fun i hi=>(clean i hi).1)⟩,
        positiveRayAnchor_reverse M hG ht hT⟩
  have fiber (F : Set E) :
      (if valid F then wt F else 0) =
        ∑ H : Set E, if valid F ∧ A F=H then wt F else 0 := by
    by_cases h : valid F
    · rw [ite_eq_left h,Finset.sum_eq_single (A F)]
      · rw [ite_eq_left ⟨h,rfl⟩]
      · intro B _ hn
        exact ite_eq_right (fun k=>hn k.2.symm)
      · simp
    · simp [h]
  calc
    _ = ∑ F : Set E,∑ H : Set E, if valid F ∧ A F=H then wt F else 0 :=
      Finset.sum_congr rfl fun F _=>fiber F
    _ = ∑ H : Set E,∑ F : Set E, if valid F ∧ A F=H then wt F else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro H _
      have e : (∑ F : Set E,if valid F ∧ A F=H then wt F else 0) =
          ∑ F : Set E,if PositiveRayGroup M H ∧ TightFullLoss M (M.E\H) H F then wt F else 0 := by
        apply Finset.sum_congr rfl
        intro F _
        by_cases nz : wt F≠0
        · exact if_congr (formal F H nz) rfl rfl
        · simp [not_ne_iff.mp nz]
      rw [e]
      by_cases good : PositiveRayGroup M H
      · simp only [good,true_and,ite_true]
        rw [←Finset.sum_filter]
        have hr : H∪(M.E\H)=M.E := by rw [union_comm,sdiff_union_of_subset good.2.1.subset]
        have hb : (M.E\H).Nonempty := by
          obtain ⟨x,hx,hnot⟩ := Set.exists_of_ssubset good.2.1
          exact ⟨x,hx,hnot⟩
        have hN : ∀ i∈(M ↾ H).E,(M ↾ H).IsNonloop i :=
          fun i hi=>restrict_isNonloop_iff.mpr ⟨hn _ (good.2.1.subset hi),hi⟩
        rw [←intrinsic_group_weight M hc hb good.1 disjoint_sdiff_right hr hN good.2.2.2.1]
        apply Finset.sum_congr rfl
        intro F hF
        unfold wt intrinsicRayTerm
        rw [packed_deficit_bracket_identity M hi hj hd ((Finset.mem_filter.mp hF).2.2.1.1.trans good.2.1.subset)]
      · simp [good]

#print axioms packed_signed_flats_equal_grouped
end KiwiLean.Speyer.Structure.Cells
