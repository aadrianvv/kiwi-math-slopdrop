module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveActivity
public import KiwiLean.SpeyerP2bcSupport.P2bFreeDilworthSupport
public import KiwiLean.SpeyerP2bcSupport.TopDeficit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem tight_reserve_coloops_of_expected (M : Matroid E) {X : Set E} (hX : X⊆M.E)
    (hXn : X.Nonempty) (hNL : ∀ i∈M.E,M.IsNonloop i)
    (hD : zRank (diagonalDilworth M hNL) M.E=2*zRank M M.E-1)
    (hT : rankDeficit M X=rankDeficit M M.E) :
    zRank (diagonalDilworth M hNL) X=2*zRank M X-1 ∧
      M.E\X⊆(diagonalDilworth M hNL).coloops := by
  let D := diagonalDilworth M hNL
  let Y := M.E\X
  have E : X∪Y=M.E := by rw [union_comm,sdiff_union_of_subset hX]
  have C := zCard_union (disjoint_sdiff_right : Disjoint X Y)
  rw [E] at C
  have T : 2*zRank M X-zCard X = 2*zRank M M.E-zCard M.E := hT
  have Ycap : zCard Y = 2*zRank M M.E-2*zRank M X := by linear_combination T-C
  have H := rank_bound_union_by_card D X Y
  change zRank D (X∪Y)≤zRank D X+zCard Y at H
  rw [E] at H
  have U : zRank D X ≤ 2*zRank M X-1 := diagonal_rank_le_part M hNL X hX hXn
  change zRank D M.E = _ at hD
  have eq : zRank D X=2*zRank M X-1 := by omega
  refine ⟨eq,?_⟩
  intro e he
  change D.IsColoop e
  rw [isColoop_iff_forall_mem_isBase]
  intro A hA
  by_contra hAe
  have AE : A⊆M.E := hA.subset_ground
  have P : (A∩X)∪(A∩Y)=A := by rw [←inter_union_distrib_left,E,inter_eq_left.mpr AE]
  have hd : Disjoint (A∩X) (A∩Y) :=
    (disjoint_sdiff_right : Disjoint X Y).mono inter_subset_right inter_subset_right
  have sum := zCard_union hd
  rw [P] at sum
  have hr := zRank_eq_zCard_of_basis hA.isBasis_ground
  change zRank D M.E=zCard A at hr
  have hAx := indep_card_le_rank (hA.indep.inter_right X) (inter_subset_right : A∩X⊆X)
  change zCard (A∩X)≤zRank D X at hAx
  have hy : A∩Y ⊂ Y := inter_subset_right.ssubset_of_ne (fun eq=> hAe ((eq.symm ▸ he : e∈A∩Y).1))
  have card : zCard (A∩Y)<zCard Y := by
    change ((A∩Y).ncard:ℤ)<(Y.ncard:ℤ)
    exact_mod_cast ncard_lt_ncard hy
  omega

theorem tight_reserve_coloops_free {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    {X : Set (Fin (n+1))} (hXn : X.Nonempty)
    (hNL : ∀ i∈M.E,M.IsNonloop i) (hp : rankTop (addFreePoint M) ≠ 0)
    (hT : rankDeficit M X=rankDeficit M M.E) :
    zRank (diagonalDilworth M hNL) X=2*zRank M X-1 ∧
      M.E\X⊆(diagonalDilworth M hNL).coloops :=
  tight_reserve_coloops_of_expected M (hg.symm ▸ subset_univ _) hXn hNL
    (rankTop_free_requires_expected_dilworth M hg hNL hp) hT

theorem tight_reserve_activity_count_free
    {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ) {X : Set (Fin (n+1))}
    (hXn : X.Nonempty) (hNL : ∀ i∈M.E,M.IsNonloop i)
    (hXNL : ∀ i∈(M ↾ X).E,(M ↾ X).IsNonloop i)
    (hp : rankTop (addFreePoint M) ≠ 0) (hT : rankDeficit M X=rankDeficit M M.E)
    (w : Set (Fin (n+1))→ℝ) (hw : Function.Injective w) (side : Bool) :
    Nat.card (oneSideBases M (diagonalDilworth M hNL) w side) =
      Nat.card (oneSideBases (M ↾ X) (diagonalDilworth (M ↾ X) hXNL) w side) :=
  activityOneSide_card_same M w hw side (hg.symm ▸ subset_univ _) hNL hXNL
    (tight_reserve_coloops_free M hg hXn hNL hp hT).2


#print axioms tight_reserve_coloops_free
#print axioms tight_reserve_activity_count_free
end KiwiLean.Speyer.Structure.Cells
