module

public import KiwiLean.SpeyerP2bcSupport.FullLossCut

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

structure FiniteRankAxioms (r : Set E → ℤ) : Prop where
  empty : r ∅ = 0
  mono : Monotone r
  submod : Submodular r
  card_le : ∀ X, r X ≤ zCard X

namespace FiniteRankAxioms
variable {r : Set E → ℤ} (h : FiniteRankAxioms r)
include h

omit [Finite E] in
theorem insert_le (X : Set E) (i : E) : r (insert i X) ≤ r X+1 := by
  by_cases hi : i∈X
  · rw [insert_eq_of_mem hi]
    omega
  · have K := h.submod X {i}
    rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hi),h.empty,
      union_singleton] at K
    have H := h.card_le ({i} : Set E)
    simp [zCard] at H
    omega

theorem eq_union_of_each_insert {I J : Set E} (H : ∀ i∈J, r (insert i I)=r I) :
    r (I∪J)=r I := by
  refine Set.Finite.induction_on (motive:=fun J _ => (∀ i∈J, r (insert i I)=r I) →
    r (I∪J)=r I) J (Set.toFinite J) ?_ ?_ H
  · simp
  · intro j J hj hfin ih H
    have H₁ := H j (mem_insert j J)
    have H₂ := ih (fun i hi => H i (mem_insert_of_mem _ hi))
    have S := h.submod (insert j I) (I∪J)
    have K : I ⊆ insert j I ∩ (I∪J) := subset_inter (subset_insert _ _) subset_union_left
    have A := h.mono K
    have E : insert j I ∪ (I∪J) = I∪insert j J := by ext i; simp only [mem_insert_iff,mem_union]; tauto
    rw [E,H₁,H₂] at S
    have B := h.mono (subset_union_left : I ⊆ I∪insert j J)
    omega

theorem eq_card_of_subset {I J : Set E} (hIJ : I ⊆ J) (hJ : r J=zCard J) :
    r I=zCard I := by
  have K := h.submod I (J\I)
  have D : Disjoint I (J\I) := disjoint_sdiff_right
  have eU : I∪(J\I) = J := union_sdiff_cancel hIJ
  rw [Set.disjoint_iff_inter_eq_empty.mp D,h.empty,eU] at K
  have eC := zCard_union D
  rw [eU] at eC
  have E := h.card_le (J\I)
  have H := h.card_le I
  omega

noncomputable def matroid : Matroid E :=
  (IndepMatroid.ofFinite (Set.toFinite (univ : Set E)) (fun I => r I=zCard I)
    (by simp [h.empty,zCard])
    (fun {_ _} hj hij => h.eq_card_of_subset hij hj)
    (fun {I J} hi hj hij => by
      by_contra! H
      have EQ (i : E) (hiJ : i ∈ J) : r (insert i I)=r I := by
        by_cases hiI : i∈I
        · rw [insert_eq_of_mem hiI]
        · have e := H i hiJ hiI
          have K := h.insert_le I i
          have A := h.mono (subset_insert i I)
          rw [zCard_insert hiI,←hi] at e
          omega
      have K := h.eq_union_of_each_insert EQ
      have A := h.mono (subset_union_right : J⊆I∪J)
      change J.ncard > I.ncard at hij
      change _ = (I.ncard:ℤ) at hi
      change _ = (J.ncard:ℤ) at hj
      omega)
    (fun {_} _ => subset_univ _)).matroid

@[simp] theorem matroid_ground : h.matroid.E=univ := rfl
@[simp] theorem matroid_indep (I : Set E) : h.matroid.Indep I ↔ r I=zCard I := Iff.rfl

theorem matroid_rank (X : Set E) : zRank h.matroid X = r X := by
  obtain ⟨B,hB⟩ := h.matroid.exists_isBasis X (by simp)
  have HB : r B=zCard B := (h.matroid_indep B).mp hB.indep
  have HE (i : E) (hi : i∈X) : r (insert i B)=r B := by
    by_cases hI : i∈B
    · rw [insert_eq_of_mem hI]
    · have e : ¬ h.matroid.Indep (insert i B) :=
        fun e => hI (hB.eq_of_subset_indep e (subset_insert _ _) (insert_subset hi hB.subset) ▸ mem_insert _ _)
      rw [h.matroid_indep,zCard_insert hI,←HB] at e
      have K := h.insert_le B i
      have A := h.mono (subset_insert i B)
      omega
  have H := h.eq_union_of_each_insert HE
  rw [union_eq_right.mpr hB.subset] at H
  rw [zRank_eq_zCard_of_basis hB,←HB,H]

#print axioms matroid_rank
end FiniteRankAxioms
end KiwiLean.Speyer.Structure.Penultimate
