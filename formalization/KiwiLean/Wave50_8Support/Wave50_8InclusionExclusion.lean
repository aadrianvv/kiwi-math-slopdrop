module

public import KiwiLean.Wave50_8Support.Wave50_8RibbonPruning
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Wave50_8

theorem upper_cut_sign_sum {α : Type*} [DecidableEq α] (I D : Finset α) :
    (∑ J ∈ I.powerset.filter (fun J => D ⊆ J), (-1:ℤ)^(I.card-J.card)) =
      if D = I then 1 else 0 := by
  classical
  by_cases hD : D ⊆ I
  · have H :
        (∑ J ∈ I.powerset.filter (fun J => D ⊆ J), (-1:ℤ)^(I.card-J.card)) =
          ∑ K ∈ (I \ D).powerset, (-1:ℤ)^K.card := by
      refine Finset.sum_bij (fun J _ => I \ J) ?_ ?_ ?_ ?_
      · intro J hJ
        have hDJ := (Finset.mem_filter.mp hJ).2
        apply Finset.mem_powerset.mpr
        intro a ha
        obtain ⟨haI,haJ⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨haI,fun haD => haJ (hDJ haD)⟩
      · intro J hJ K hK he
        have hj := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        have hk := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        have H' := congrArg (fun s => I \ s) he
        simpa only [Finset.sdiff_sdiff_eq_self hj,Finset.sdiff_sdiff_eq_self hk] using H'
      · intro K hK
        have hk := Finset.mem_powerset.mp hK
        have hkI : K ⊆ I := fun a ha => (Finset.mem_sdiff.mp (hk ha)).1
        refine ⟨I \ K,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩,
          Finset.sdiff_sdiff_eq_self hkI⟩
        intro a ha
        exact Finset.mem_sdiff.mpr ⟨hD ha,fun hka => (Finset.mem_sdiff.mp (hk hka)).2 ha⟩
      · intro J hJ
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)]
    rw [H,Finset.sum_powerset_neg_one_pow_card]
    have HH : I \ D = ∅ ↔ D = I := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hD h,fun h => h ▸ Finset.Subset.rfl⟩
    simp only [HH]
  · have E : I.powerset.filter (fun J => D ⊆ J) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hJ
      exact hD ((Finset.mem_filter.mp hJ).2.trans
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1))
    have hNE : D ≠ I := fun h => hD (by rw [h])
    rw [E,Finset.sum_empty,ite_eq_right hNE]

/-- Inclusion–exclusion for exact descent counting, valid in any
finite family equipped with a cut signature. -/
theorem exact_cut_count_from_contained {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset β) (cuts : β → Finset α) (I : Finset α) :
    (∑ J ∈ I.powerset, (-1:ℤ)^(I.card-J.card) *
        ((P.filter (fun p => cuts p ⊆ J)).card:ℤ)) =
      ((P.filter (fun p => cuts p = I)).card:ℤ) := by
  classical
  have E (Q : Finset β) : (Q.card:ℤ) = ∑ _ ∈ Q, (1:ℤ) := by simp
  simp_rw [E,Finset.mul_sum,Finset.sum_filter,mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter,upper_cut_sign_sum]

#print axioms exact_cut_count_from_contained
end KiwiLean.Wave50_8
