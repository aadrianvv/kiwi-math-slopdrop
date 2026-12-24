module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverPartitionRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem receiverAppendable_union (N R : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (y : Option E→ℝ) (hy : y∈matroidBasePolytope (freeMarked N)) (hp : y none<1)
    {W₁ W₂ : Set E} (h₁ : receiverAppendable N R C y W₁) (h₂ : receiverAppendable N R C y W₂) :
    receiverAppendable N R C y (W₁∪W₂) := by
  classical
  rcases h₁ with ⟨w₁,s₁,a₁,e₁⟩
  rcases h₂ with ⟨w₂,s₂,a₂,e₂⟩
  let L₁ := N.E\W₁
  let L₂ := N.E\W₂
  let J := N.E\(W₁∪W₂)
  let X := W₁\W₂
  let Y := W₂\W₁
  let Z := W₁∩W₂
  let M := N ／ J
  have wu : W₁∪W₂⊆N.E := union_subset w₁ w₂
  have eJ : J=L₁∩L₂ := by ext x; simp [J,L₁,L₂,not_or,and_assoc,and_left_comm]
  have eL₁ : J∪Y=L₁ := by
    ext x; have K := @w₂ x; simp only [J,Y,L₁,mem_union,mem_sdiff] at *; tauto
  have eL₂ : J∪X=L₂ := by
    ext x; have K := @w₁ x; simp only [J,X,L₂,mem_union,mem_sdiff] at *; tauto
  have xyJ : (X∪Y)∪J=L₁∪L₂ := by
    ext x; have K := @w₁ x; have H := @w₂ x
    simp only [J,X,Y,L₁,L₂,mem_union,mem_sdiff] at *; tauto
  have E₀ : (X∪Y)∪Z=W₁∪W₂ := by
    ext x; simp only [X,Y,Z,mem_union,mem_sdiff,mem_inter_iff]; tauto
  have uu₁ : X∪Z=W₁ := by
    ext x; simp only [X,Z,mem_sdiff,mem_union,mem_inter_iff]; tauto
  have uu₂ : Y∪Z=W₂ := by
    ext x; simp only [Y,Z,mem_sdiff,mem_union,mem_inter_iff]; tauto
  have mG : M.E=W₁∪W₂ := by rw [contract_ground]; exact sdiff_sdiff_cancel_left wu
  have xg : X⊆M.E := mG ▸ (sdiff_subset.trans subset_union_left)
  have yg : Y⊆M.E := mG ▸ (sdiff_subset.trans subset_union_right)
  have zg : Z⊆M.E := mG ▸ (inter_subset_left.trans subset_union_left)
  have hxy : Disjoint X Y := disjoint_left.mpr fun e ha hb=>ha.2 hb.1
  have hxz : Disjoint X Z := disjoint_left.mpr fun e ha hb=>ha.2 hb.2
  have hyz : Disjoint Y Z := disjoint_left.mpr fun e ha hb=>ha.2 hb.1
  have sz : alwaysSaturated R Z := (alwaysSaturated_inter_union R s₁ s₂).1
  have sx : alwaysSaturated R X := alwaysSaturated_sdiff R s₂ s₁
  have sy : alwaysSaturated R Y := alwaysSaturated_sdiff R s₁ s₂
  have active := oldActiveLabels_closed N C hAll cut y hy hp a₁ a₂
  have modular : zRank N L₁+zRank N L₂=zRank N J+zRank N (L₁∪L₂) := by
    rw [eJ]; exact active.2.2
  have mx : M ／ X=R ↾ W₂ := by rw [contract_contract,eL₂]; exact e₂
  have my : M ／ Y=R ↾ W₁ := by rw [contract_contract,eL₁]; exact e₁
  have mh : M ／ (X∪Y)=R ↾ Z := by
    rw [union_comm X Y,←contract_contract,my]
    have K : W₁\Z=X := by ext x; simp [X,Z]
    rw [←K]
    exact alwaysSaturated_contract_restrict R sz s₁ inter_subset_left
  have addXY : zRank M (X∪Y)=zRank M X+zRank M Y := by
    have H := zRank_contract_add N (sdiff_subset : J⊆N.E) (show X⊆N.E\J from xg)
    have K := zRank_contract_add N (sdiff_subset : J⊆N.E) (show Y⊆N.E\J from yg)
    have V := zRank_contract_add N (sdiff_subset : J⊆N.E) (show X∪Y⊆N.E\J from union_subset xg yg)
    rw [union_comm X J,eL₂] at H
    rw [union_comm Y J,eL₁] at K
    rw [xyJ] at V
    change zRank M X+zRank N J=zRank N L₂ at H
    change zRank M Y+zRank N J=zRank N L₁ at K
    change zRank M (X∪Y)+zRank N J=zRank N (L₁∪L₂) at V
    omega
  have cx := zRank_contract_add M yg (fun x hx=>⟨xg hx,fun hy=>disjoint_left.mp hxy hx hy⟩)
  have cy := zRank_contract_add M xg (fun x hy=>⟨yg hy,fun hx=>disjoint_left.mp hxy hx hy⟩)
  have ex : zRank M X=zRank (M ／ Y) X := by omega
  have ey : zRank M Y=zRank (M ／ X) Y := by rw [union_comm] at cy; omega
  have eRX : M ↾ X=R ↾ X := by
    rw [←rankPreserving_contract_restr_eq M yg (fun x hx=>⟨xg hx,fun hy=>disjoint_left.mp hxy hx hy⟩) ex,
      my,restrict_restrict_eq R sdiff_subset]
  have eRY : M ↾ Y=R ↾ Y := by
    rw [←rankPreserving_contract_restr_eq M xg (fun x hy=>⟨yg hy,fun hx=>disjoint_left.mp hxy hx hy⟩) ey,
      mx,restrict_restrict_eq R sdiff_subset]
  have z₁ : zRank (M ／ X) Z=zRank ((M ／ (X∪Y)) ↾ Z) Z := by
    rw [mx,mh,restrict_restrict_eq _ Subset.rfl]
    unfold zRank
    rw [restrict_eRk_eq _ (inter_subset_right : Z⊆W₂),restrict_eRk_eq _ Subset.rfl]
  have z₂ : zRank (M ／ Y) Z=zRank ((M ／ (X∪Y)) ↾ Z) Z := by
    rw [my,mh,restrict_restrict_eq _ Subset.rfl]
    unfold zRank
    rw [restrict_eRk_eq _ (inter_subset_left : Z⊆W₁),restrict_eRk_eq _ Subset.rfl]
  have eRZ : M ↾ Z=R ↾ Z := by
    rw [←(receiver_union_common_block M xg yg hxy
      (fun x hx=>⟨zg hx,fun hv=>disjoint_left.mp hxz hv hx⟩)
      (fun x hx=>⟨zg hx,fun hv=>disjoint_left.mp hyz hv hx⟩)
      addXY z₁ z₂).2.2,mh,restrict_restrict_eq _ Subset.rfl]
  have rrX (D : Set E) (h : D⊆X) : zRank M D=zRank R D := by
    have C := congrArg (fun (t : Matroid E)=>zRank t D) eRX
    simpa [zRank,restrict_eRk_eq _ h] using C
  have rrY (D : Set E) (h : D⊆Y) : zRank M D=zRank R D := by
    have C := congrArg (fun (t : Matroid E)=>zRank t D) eRY
    simpa [zRank,restrict_eRk_eq _ h] using C
  have rrZ (D : Set E) (h : D⊆Z) : zRank M D=zRank R D := by
    have C := congrArg (fun (t : Matroid E)=>zRank t D) eRZ
    simpa [zRank,restrict_eRk_eq _ h] using C
  have rd : Z⊆M.E\(X∪Y) := fun x hx=>⟨zg hx,fun h=>h.elim
    (fun h=>disjoint_left.mp hxz h hx) (fun h=>disjoint_left.mp hyz h hx)⟩
  have addM : zRank M ((X∪Y)∪Z)=zRank M X+zRank M Y+zRank M Z := by
    have H := zRank_contract_add M (union_subset xg yg) rd
    rw [mh,union_comm Z (X∪Y),addXY] at H
    have J0 : zRank (R ↾ Z) Z=zRank M Z := by
      unfold zRank
      rw [restrict_eRk_eq _ Subset.rfl]
      exact (rrZ _ Subset.rfl).symm
    omega
  have addR : zRank R ((X∪Y)∪Z)=zRank R X+zRank R Y+zRank R Z := by
    rw [alwaysSaturated_disjoint_add R ((alwaysSaturated_inter_union R sx sy).2.1) sz
      (disjoint_union_left.mpr ⟨hxz,hyz⟩),alwaysSaturated_disjoint_add R sx sy hxy]
  have ja : J∈oldActiveLabels N C y := by rw [eJ]; exact active.1
  refine ⟨wu,(alwaysSaturated_inter_union R s₁ s₂).2.1,ja,?_⟩
  change M=R ↾ (W₁∪W₂)
  apply matroid_eq_of_zRanks (mG.trans restrict_ground_eq.symm)
  intro D hd
  rw [mG] at hd
  have dD : D⊆(X∪Y)∪Z := E₀.symm ▸ hd
  have H := rank_separates_three_parts M hxy hxz hyz addM dD
  have K := rank_separates_three_parts R hxy hxz hyz addR dD
  have r : zRank (R ↾ (W₁∪W₂)) D=zRank R D := by unfold zRank; rw [restrict_eRk_eq _ hd]
  rw [r,H,K,rrX _ inter_subset_right,rrY _ inter_subset_right,rrZ _ inter_subset_right]

#print axioms receiverAppendable_union
end KiwiLean.Speyer.Structure.Penultimate
