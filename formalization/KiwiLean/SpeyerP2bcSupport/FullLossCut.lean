module

public import KiwiLean.SpeyerP2bcSupport.ActualDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical
variable {E : Type*} [finE : Finite E]

noncomputable def rankLoss (M : Matroid E) (B X : Set E) : ℤ :=
  zRank M X + zRank M B - zRank M (X∪B)

def FullLoss (M : Matroid E) (B H X : Set E) : Prop :=
  X ⊆ H ∧ rankLoss M B X = rankLoss M B H

theorem rankLoss_mono (M : Matroid E) (B : Set E) : Monotone (rankLoss M B) := by
  intro X Y h
  have K := zRank_submod M Y (X∪B)
  have eU : Y ∪ (X∪B) = Y∪B := by
    rw [←union_assoc,union_eq_self_of_subset_right h]
  rw [eU] at K
  have E : X ⊆ Y ∩ (X∪B) := subset_inter h subset_union_left
  have J := zRank_mono M E
  unfold rankLoss
  omega

theorem fullLoss_union_left (M : Matroid E) (B H : Set E) {X Y : Set E}
    (hX : FullLoss M B H X) (hY : Y ⊆ H) :
    FullLoss M B H (X∪Y) := by
  refine ⟨union_subset hX.1 hY,le_antisymm ?_ ?_⟩
  · exact rankLoss_mono M B (union_subset hX.1 hY)
  · rw [←hX.2]
    exact rankLoss_mono M B subset_union_left

/-- A modular pair in the full-loss cut has its intersection in the cut.
This is the rank inequality used when combining incoming Boolean cells. -/
theorem fullLoss_inter_of_modular (M : Matroid E) (B H : Set E) {X Y : Set E}
    (hX : FullLoss M B H X) (hY : FullLoss M B H Y)
    (hmod : zRank M X + zRank M Y = zRank M (X∩Y) + zRank M (X∪Y)) :
    FullLoss M B H (X∩Y) := by
  have Hu := (fullLoss_union_left M B H hX hY.1).2
  have K := zRank_submod M (X∪B) (Y∪B)
  have hU : (X∪B) ∪ (Y∪B) = (X∪Y)∪B := by ext i; simp only [mem_union]; tauto
  have hI : (X∪B) ∩ (Y∪B) = (X∩Y)∪B := by ext i; simp only [mem_union,mem_inter_iff]; tauto
  rw [hU,hI] at K
  have h1 := hX.2
  have h2 := hY.2
  have h3 := rankLoss_mono M B (inter_subset_left.trans hX.1 : X∩Y ⊆ H)
  unfold rankLoss at h1 h2 h3 Hu
  refine ⟨inter_subset_left.trans hX.1,?_⟩
  unfold rankLoss
  omega

omit finE in
theorem rankLoss_empty (M : Matroid E) (B : Set E) : rankLoss M B ∅ = 0 := by
  simp [rankLoss,zRank]

theorem fullLoss_empty_not_of_connected (M : Matroid E) (hM : CircuitConnected M)
    {B H : Set E} (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E) :
    ¬ FullLoss M B H ∅ := by
  intro hm
  have hh := hm.2
  rw [rankLoss_empty,rankLoss,hE] at hh
  have HS : RankSplit (zRank M) M.E H B := ⟨hH,hB,hd,hE,by omega⟩
  exact ((rankConnected_iff_circuitConnected M).mpr hM) H B HS

include finE in
/-- The full-rank-loss cut preserves the rank of every set in the
exterior factor, not only the rank of its whole ground. -/
theorem fullLoss_exterior_contraction_ranks (M : Matroid E) {B H X Z : Set E}
    (hX : FullLoss M B H X) (hZ : Z ⊆ B) (hd : Disjoint H B) (hE : H∪B=M.E) :
    zRank (M ／ X) Z = zRank (M ／ H) Z := by
  have hx := hX.1
  have gH : H ⊆ M.E := hE ▸ subset_union_left
  have gZ : Z ⊆ M.E := hZ.trans (hE ▸ subset_union_right)
  have dZ : Disjoint H Z := hd.mono_right hZ
  have cf₁ := zRank_contract_add M (hx.trans gH)
    (subset_sdiff.mpr ⟨gZ,(dZ.mono_left hx).symm⟩ : Z ⊆ M.E \ X)
  have cf₂ := zRank_contract_add M gH (subset_sdiff.mpr ⟨gZ,dZ.symm⟩ : Z ⊆ M.E \ H)
  have sub₁ := zRank_submod M (H∪Z) (X∪B)
  have sub₂ := zRank_submod M H (X∪Z)
  have hi : (H∪Z) ∩ (X∪B) = X∪Z := by
    ext i
    simp only [mem_inter_iff,mem_union]
    have K := (Set.disjoint_left.mp hd) (a:=i)
    have hxi := hx (a:=i)
    have hzi := hZ (a:=i)
    tauto
  have hu : (H∪Z) ∪ (X∪B) = H∪B := by
    ext i
    simp only [mem_union]
    have hxi := hx (a:=i)
    have hzi := hZ (a:=i)
    tauto
  have hi₂ : H∩(X∪Z) = X := by
    ext i
    simp only [mem_inter_iff,mem_union]
    have K := (Set.disjoint_left.mp dZ) (a:=i)
    have hxi := hx (a:=i)
    tauto
  have hu₂ : H∪(X∪Z) = H∪Z := by
    rw [←union_assoc,union_eq_self_of_subset_right hx]
  rw [hi,hu] at sub₁
  rw [hi₂,hu₂] at sub₂
  rw [union_comm Z X] at cf₁
  rw [union_comm Z H] at cf₂
  have E := hX.2
  unfold rankLoss at E
  omega

#print axioms fullLoss_inter_of_modular
end KiwiLean.Speyer.Structure.Penultimate
