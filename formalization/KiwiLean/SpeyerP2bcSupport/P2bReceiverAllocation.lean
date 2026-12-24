module

public import KiwiLean.SpeyerP2bcSupport.P2bOccupationWeight
public import KiwiLean.SpeyerP2bcSupport.ReceiverBoolean

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E J : Type} [Finite E] [Fintype J]

theorem receiver_basis_deficit_allocation (M : Matroid E) {I L : Set E} (hI : M.IsBase I)
    (blocks : J→Set E) (r : J→ℤ)
    (bg : ∀ j, blocks j⊆M.E)
    (rk : ∀ j,zRank M (M.E\blocks j)=zRank M M.E-r j)
    (totalR : (∑ j,r j)=zRank M M.E-zRank M L)
    (totalI : (∑ j,zCard (I∩blocks j))=zCard I-zCard (I∩L)) :
    (∑ j,(zRank M (M.E\blocks j)-zCard (I∩(M.E\blocks j))))=zRank M L-zCard (I∩L) := by
  have H (j : J) : zCard (I∩(M.E\blocks j))=zCard I-zCard (I∩blocks j) := by
    have d : Disjoint (I∩blocks j) (I∩(M.E\blocks j)) :=
      (disjoint_sdiff_right : Disjoint (blocks j) (M.E\blocks j)).mono inter_subset_right inter_subset_right
    have E' : (I∩blocks j)∪(I∩(M.E\blocks j))=I := by
      rw [←inter_union_distrib_left,union_comm (blocks j) _,sdiff_union_of_subset (bg j),
        inter_eq_left.mpr hI.subset_ground]
    have K := zCard_union d
    rw [E'] at K
    omega
  have F (j : J) : zRank M (M.E\blocks j)-zCard (I∩(M.E\blocks j))=zCard (I∩blocks j)-r j := by
    rw [rk,H,card_base_to_rank M hI]
    ring
  calc
    _ = ∑ j,(zCard (I∩blocks j)-r j) := Finset.sum_congr rfl fun j _=>F j
    _ = _ := by
      rw [Finset.sum_sub_distrib,totalI,totalR,card_base_to_rank M hI]
      ring

omit [Finite E] [Fintype J] in
theorem boolean_receiver_full_share (S : Finset J) (w : ℝ) :
    (∑ T ∈ S.powerset,w*(-1:ℝ)^T.card)=if S=∅ then w else 0 := by
  classical
  by_cases he : S=∅
  · subst S; simp
  rw [ite_eq_right he,←Finset.mul_sum,Finset.sum_powerset_apply_card (fun n : ℕ=>(-1:ℝ)^n)]
  have H : ∑ k∈Finset.range (S.card+1),(-1:ℝ)^k*(S.card.choose k:ℝ)=0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (n:=S.card)
      (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  have K : (∑ k∈Finset.range (S.card+1), S.card.choose k • ((-1:ℝ)^k))=0 := by
    simpa only [nsmul_eq_mul,mul_comm] using H
  rw [K,mul_zero]

omit [Finite E] [Fintype J] in
theorem receiver_boolean_weights_nonnegative (S : Finset J) (occupied : Bool) (w : ℝ) (hw : 0≤w) :
    0≤∑ T∈S.powerset, w*((-1:ℝ)^T.card/(if occupied then 1 else (T.card+1:ℝ))) := by
  cases occupied
  · exact boolean_receiver_nonnegative S w hw
  · simp only [ite_true,div_one,boolean_receiver_full_share]
    split <;> positivity

#print axioms receiver_boolean_weights_nonnegative
#print axioms receiver_basis_deficit_allocation
end KiwiLean.Speyer.Structure.Penultimate
