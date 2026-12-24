module

public import KiwiLean.SpeyerP2bcSupport.P2bAppendableDown

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem rank_add_at_subsets_of_disjoint_add (M : Matroid E) {A B X Y : Set E} (hd : Disjoint A B)
    (hAB : zRank M (A∪B)=zRank M A+zRank M B) (hX : X⊆A) (hY : Y⊆B) :
    zRank M (X∪Y)=zRank M X+zRank M Y := by
  have K := zRank_submod M (A∪Y) B
  have ha : (A∪Y)∩B=Y := by
    ext x; have H := (Set.disjoint_left.mp hd) (a:=x); have J := @hY x
    simp only [mem_union,mem_inter_iff]
    tauto
  have hb : (A∪Y)∪B=A∪B := by
    ext x; have H := @hY x
    simp only [mem_union]; tauto
  change zRank M ((A∪Y)∩B)+zRank M ((A∪Y)∪B) ≤ zRank M (A∪Y)+zRank M B at K
  rw [ha,hb,hAB] at K
  have H := zRank_submod M (X∪Y) A
  have ia : (X∪Y)∩A=X := by
    ext x; have H := (Set.disjoint_left.mp hd) (a:=x); have J := @hY x; have P := @hX x
    simp only [mem_union,mem_inter_iff]; tauto
  have ib : (X∪Y)∪A=A∪Y := by
    ext x; have H := @hX x; simp only [mem_union]; tauto
  change zRank M ((X∪Y)∩A)+zRank M ((X∪Y)∪A)≤zRank M (X∪Y)+zRank M A at H
  rw [ia,ib] at H
  have T := zRank_submod M X Y
  change zRank M (X∩Y)+zRank M (X∪Y)≤zRank M X+zRank M Y at T
  rw [Set.disjoint_iff_inter_eq_empty.mp (hd.mono hX hY),show zRank M ∅=0 by simp [zRank],zero_add] at T
  omega

theorem rank_separates_three_parts (M : Matroid E) {X Y Z D : Set E}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hadd : zRank M ((X∪Y)∪Z)=zRank M X+zRank M Y+zRank M Z)
    (hD : D⊆(X∪Y)∪Z) :
    zRank M D=zRank M (D∩X)+zRank M (D∩Y)+zRank M (D∩Z) := by
  have upper (A B : Set E) (hd : Disjoint A B) : zRank M (A∪B)≤zRank M A+zRank M B := by
    have H := zRank_submod M A B
    change zRank M (A∩B)+zRank M (A∪B)≤zRank M A+zRank M B at H
    rwa [Set.disjoint_iff_inter_eq_empty.mp hd,show zRank M ∅=0 by simp [zRank],zero_add] at H
  have nd : Disjoint (X∪Y) Z := disjoint_union_left.mpr ⟨hXZ,hYZ⟩
  have HK := upper X Y hXY
  have HM := upper (X∪Y) Z nd
  have ab : zRank M (X∪Y)=zRank M X+zRank M Y := by omega
  have ab' : zRank M ((X∪Y)∪Z)=zRank M (X∪Y)+zRank M Z := by omega
  have H₁ := rank_add_at_subsets_of_disjoint_add M nd ab'
    (inter_subset_right : D∩(X∪Y)⊆X∪Y) (inter_subset_right : D∩Z⊆Z)
  have H₂ := rank_add_at_subsets_of_disjoint_add M hXY ab
    (inter_subset_right : D∩X⊆X) (inter_subset_right : D∩Y⊆Y)
  rw [←inter_union_distrib_left,inter_eq_left.mpr hD] at H₁
  rw [←inter_union_distrib_left] at H₂
  omega

#print axioms rank_separates_three_parts
end KiwiLean.Speyer.Structure.Penultimate
