module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardDefect
public import KiwiLean.SpeyerP2bcSupport.ReceiverUnion

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem rankPreserving_contract_restr_eq (M : Matroid E) {F D : Set E}
    (hF : F⊆M.E) (hD : D⊆M.E\F)
    (same : zRank M D=zRank (M ／ F) D) :
    (M ／ F) ↾ D = M ↾ D := by
  apply matroid_eq_of_zRanks (by rw [restrict_ground_eq,restrict_ground_eq])
  intro X hx
  rw [restrict_ground_eq] at hx
  have E' : zRank ((M ／ F) ↾ D) X=zRank (M ／ F) X := by
    unfold zRank
    rw [restrict_eRk_eq _ hx]
  have F' : zRank (M ↾ D) X=zRank M X := by
    unfold zRank
    rw [restrict_eRk_eq _ hx]
  rw [E',F']
  have ub : X⊆M.E\F := hx.trans hD
  have lo : zRank (M ／ F) X≤zRank M X := by
    simpa [zRank] using receiver_exterior_rank_ge M hF (empty_subset F) ub
  have U : (X∪F)∪D=D∪F := by
    ext x
    have H := @hx x
    simp only [mem_union]
    tauto
  have I : (X∪F)∩D=X := by
    ext x
    have H := @hx x
    have K := @hD x
    simp only [mem_inter_iff,mem_union,mem_sdiff] at K ⊢
    tauto
  have s := zRank_submod M (X∪F) D
  change zRank M ((X∪F)∩D)+zRank M ((X∪F)∪D)≤zRank M (X∪F)+zRank M D at s
  rw [I,U,←zRank_contract_add M hF hD,←zRank_contract_add M hF ub] at s
  omega

theorem receiver_union_common_block (M : Matroid E) {X Y Z : Set E}
    (hX : X⊆M.E) (hY : Y⊆M.E)
    (hXY : Disjoint X Y) (hzX : Z⊆M.E\X) (hzY : Z⊆M.E\Y)
    (hxy : zRank M (X∪Y)=zRank M X+zRank M Y)
    (hZ₁ : zRank (M ／ X) Z=zRank ((M ／ (X∪Y)) ↾ Z) Z)
    (hZ₂ : zRank (M ／ Y) Z=zRank ((M ／ (X∪Y)) ↾ Z) Z) :
    (M ／ X) ↾ Z=M ↾ Z ∧ (M ／ Y) ↾ Z=M ↾ Z ∧ (M ／ (X∪Y)) ↾ Z=M ↾ Z := by
  let d := zRank ((M ／ (X∪Y)) ↾ Z) Z
  have dE : d=zRank (M ／ (X∪Y)) Z := by
    unfold d zRank
    rw [restrict_eRk_eq _ Subset.rfl]
  have hU : X∪Y⊆M.E := union_subset hX hY
  have hzU : Z⊆M.E\(X∪Y) := by
    intro x h
    exact ⟨(hzX h).1,fun hx=>hx.elim (hzX h).2 (hzY h).2⟩
  have eX := zRank_contract_add M hX hzX
  have eY := zRank_contract_add M hY hzY
  have eU := zRank_contract_add M hU hzU
  rw [union_comm Z X,hZ₁,add_comm] at eX
  rw [union_comm Z Y,hZ₂,add_comm] at eY
  rw [union_comm Z (X∪Y),←dE,hxy] at eU
  have Zrank : zRank M Z=d := receiver_common_rank (zRank M) (zRank_submod M)
    (by simp [zRank]) hXY (disjoint_sdiff_right.mono_right hzX) d eX.symm eY.symm (by linarith)
  exact ⟨rankPreserving_contract_restr_eq M hX hzX (Zrank.trans hZ₁.symm),
    rankPreserving_contract_restr_eq M hY hzY (Zrank.trans hZ₂.symm),
    rankPreserving_contract_restr_eq M hU hzU (Zrank.trans dE)⟩

#print axioms receiver_union_common_block
end KiwiLean.Speyer.Structure.Penultimate
