module

public import KiwiLean.SpeyerP2bcSupport.ActiveCutLattice

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

noncomputable def rankDeficit (M : Matroid E) (X : Set E) : ℤ := 2*zRank M X-zCard X

theorem rankDeficit_modular_card (M : Matroid E) (X Y : Set E) :
    rankDeficit M X+rankDeficit M Y =
      rankDeficit M (X∩Y)+rankDeficit M (X∪Y)+
        2*(zRank M X+zRank M Y-zRank M (X∩Y)-zRank M (X∪Y)) := by
  have H (A B : Set E) : zCard (A\B)+zCard (A∩B)=zCard A := by
    have H := zCard_union (disjoint_sdiff_inter (s:=A) (t:=B))
    rw [Set.sdiff_union_inter] at H
    exact H.symm
  have P := zCard_union (disjoint_sdiff_left : Disjoint (X\Y) Y)
  rw [sdiff_union_self] at P
  have Q := H X Y
  unfold rankDeficit
  omega

theorem rankDeficit_contract_of_subset (M : Matroid E) {L Y : Set E}
    (hL : L⊆Y) (hY : Y⊆M.E) :
    rankDeficit (M ／ L) (Y\L) = rankDeficit M Y-rankDeficit M L := by
  have h := zRank_contract_add M (hL.trans hY) (sdiff_subset_sdiff_left hY : Y\L⊆M.E\L)
  have U : (Y\L)∪L=Y := by rw [sdiff_union_self,union_eq_self_of_subset_right hL]
  rw [U] at h
  have H := zCard_union (disjoint_sdiff_left : Disjoint (Y\L) L)
  rw [U] at H
  unfold rankDeficit
  omega

/-- A proper tight obstruction in a receiver restricts to a proper, nonempty
tight obstruction in the sender. The last assumption is the strict-deficit
criterion for the positive-excess external components. -/
theorem tight_receiver_intersection (M : Matroid E) (hM : CircuitConnected M) {B H L G : Set E}
    (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E)
    (hL : FullLoss M B H L) (hG : FullLoss M B H G) (hproper : G≠H)
    (hdL : rankDeficit M L ≤ 1) (hdG : rankDeficit M G=rankDeficit M H)
    (lowerL : ∀ X ⊆ L, X.Nonempty → rankDeficit M L ≤ rankDeficit M X)
    (lowerH : ∀ X ⊆ H, X.Nonempty → rankDeficit M H ≤ rankDeficit M X)
    (strictExt : ∀ X ⊂ (H\L),
      rankDeficit (M ／ L) (H\L) < rankDeficit (M ／ L) X) :
    (L∩G).Nonempty ∧ L∩G ⊂ L ∧
      rankDeficit M (L∩G)=rankDeficit M L ∧
      FullLoss M B H (L∩G) := by
  have hLne : L.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hL
    exact fullLoss_empty_not_of_connected M hM hB hH hd hE hL
  have hUne : (L∪G).Nonempty := hLne.mono subset_union_left
  have lowU := lowerH (L∪G) (union_subset hL.1 hG.1) hUne
  have E := rankDeficit_modular_card M L G
  have S := zRank_submod M L G
  change zRank M (L∩G)+zRank M (L∪G) ≤ zRank M L+zRank M G at S
  have hI : (L∩G).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have E₀ : rankDeficit M (L∩G)=0 := by rw [he]; simp [rankDeficit,zRank,zCard]
    have hm : zRank M L+zRank M G = zRank M (L∩G)+zRank M (L∪G) := by omega
    have K := fullLoss_inter_of_modular M B H hL hG hm
    rw [he] at K
    exact fullLoss_empty_not_of_connected M hM hB hH hd hE K
  have lowI := lowerL (L∩G) inter_subset_left hI
  have eU : rankDeficit M (L∪G)=rankDeficit M H := by omega
  have eI : rankDeficit M (L∩G)=rankDeficit M L := by omega
  have hm : zRank M L+zRank M G=zRank M (L∩G)+zRank M (L∪G) := by omega
  have eH : L∪G=H := by
    by_contra hn
    have sb : L∪G⊆H := union_subset hL.1 hG.1
    have hd' : (L∪G)\L ⊂ H\L := by
      refine (sdiff_subset_sdiff_left sb).ssubset_of_ne ?_
      intro h
      apply hn
      calc
        L∪G = ((L∪G)\L)∪L := (by rw [sdiff_union_self,union_eq_self_of_subset_right subset_union_left])
        _ = (H\L)∪L := by rw [h]
        _ = H := by rw [sdiff_union_self,union_eq_self_of_subset_right hL.1]
    have K := strictExt _ hd'
    have hHE : H⊆M.E := hE ▸ subset_union_left
    rw [rankDeficit_contract_of_subset M hL.1 hHE,
      rankDeficit_contract_of_subset M subset_union_left (sb.trans hHE),eU] at K
    exact lt_irrefl _ K
  have hg : L∩G⊂L := by
    refine inter_subset_left.ssubset_of_ne ?_
    intro h
    have Ls : L⊆G := h ▸ inter_subset_right
    exact hproper ((union_eq_right.mpr Ls).symm.trans eH)
  exact ⟨hI,hg,eI,fullLoss_inter_of_modular M B H hL hG hm⟩

#print axioms tight_receiver_intersection
end KiwiLean.Speyer.Structure.Penultimate
