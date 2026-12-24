module

public import KiwiLean.SpeyerP2bcSupport.P2cPolynomialBase

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical Polynomial

variable {E : Type*} [Finite E]

def ProperTwoSeparation (M : Matroid E) (A B : Set E) : Prop :=
  Disjoint A B ∧ A∪B=M.E ∧ 2≤ A.ncard ∧ 2≤ B.ncard ∧
    zRank M A+zRank M B=zRank M M.E+1

noncomputable def sideLoss (M : Matroid E) (X Y : Set E) : ℤ :=
  zRank M X+zRank M Y-zRank M (X∪Y)

theorem sideLoss_nonneg (M : Matroid E) {X Y : Set E} (hd : Disjoint X Y) :
    0≤ sideLoss M X Y := by
  have H := zRank_submod M X Y
  rw [Set.disjoint_iff_inter_eq_empty.mp hd] at H
  simp [zRank] at H
  unfold sideLoss zRank
  omega

omit [Finite E] in
theorem sideLoss_comm (M : Matroid E) (X Y : Set E) :
    sideLoss M X Y=sideLoss M Y X := by
  simp [sideLoss,union_comm,add_comm]

theorem sideLoss_mono_left (M : Matroid E) {X A Y : Set E} (h : X⊆A) (hd : Disjoint A Y) :
    sideLoss M X Y≤ sideLoss M A Y := by
  have H := zRank_submod M A (X∪Y)
  have he : A∩(X∪Y)=X := by
    rw [inter_union_distrib_left,inter_eq_right.mpr h,Set.disjoint_iff_inter_eq_empty.mp hd,union_empty]
  have hu : A∪(X∪Y)=A∪Y := by rw [←union_assoc,union_eq_self_of_subset_right h]
  rw [he,hu] at H
  unfold sideLoss
  omega

theorem sideLoss_mono_right (M : Matroid E) {X Y B : Set E} (h : Y⊆B) (hd : Disjoint X B) :
    sideLoss M X Y≤ sideLoss M X B := by
  rw [sideLoss_comm M X Y,sideLoss_comm M X B]
  exact sideLoss_mono_left M h hd.symm

theorem proper_two_sep_rank_loss (M : Matroid E) {A B X Y : Set E}
    (h : ProperTwoSeparation M A B) (hX : X⊆A) (hY : Y⊆B) :
    (0≤ sideLoss M X B ∧ sideLoss M X B≤1) ∧
    (0≤ sideLoss M A Y ∧ sideLoss M A Y≤1) ∧
    sideLoss M X Y=if sideLoss M X B=1 ∧ sideLoss M A Y=1 then 1 else 0 := by
  obtain ⟨hd,hE,_,_,hr⟩ := h
  have h1 : sideLoss M A B=1 := by unfold sideLoss; rw [hE]; omega
  have hXB := sideLoss_nonneg M (hd.mono_left hX)
  have hAY := sideLoss_nonneg M (hd.mono_right hY)
  have hXY := sideLoss_nonneg M (hd.mono hX hY)
  have H₁ := (sideLoss_mono_left M hX hd).trans_eq h1
  have H₂ := (sideLoss_mono_right M hY hd).trans_eq h1
  have H₃ := sideLoss_mono_left M hX (hd.mono_right hY)
  have H₄ := sideLoss_mono_right M hY (hd.mono_left hX)
  refine ⟨⟨hXB,H₁⟩,⟨hAY,H₂⟩,?_⟩
  split
  · next hv =>
    have H := zRank_submod M (A∪Y) (X∪B)
    have hI : (A∪Y)∩(X∪B)=X∪Y := by
      ext e
      have hh (hA : e ∈ A) (hB : e ∈ B) : False := (Set.disjoint_left.mp hd) hA hB
      have hhX := hX (a:=e)
      have hhY := hY (a:=e)
      simp only [mem_inter_iff,mem_union]
      tauto
    have hU : (A∪Y)∪(X∪B)=M.E := by
      rw [←hE]
      ext e
      have hhX := hX (a:=e)
      have hhY := hY (a:=e)
      simp only [mem_union]
      tauto
    rw [hI,hU] at H
    rcases hv with ⟨hL,hR⟩
    apply le_antisymm (H₃.trans H₂)
    unfold sideLoss at hL hR ⊢
    omega
  · next hn =>
    by_contra he
    exact hn ⟨by omega,by omega⟩

#print axioms proper_two_sep_rank_loss
end KiwiLean.Speyer.Structure.Cells
