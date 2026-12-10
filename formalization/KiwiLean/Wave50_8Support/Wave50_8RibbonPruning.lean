module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Wave50_8

/-- Ribbon inclusion–exclusion with forbidden cuts. Young subgroup
fixed-point counts vanish whenever a cut splits a cycle, so an
alternating sum over all cut sets reduces to the filtered lattice with
the indicated global sign. -/
theorem prune_ribbon_cuts {α : Type*} [DecidableEq α] (I : Finset α)
    (allowed : α → Prop) [DecidablePred allowed] (value : Finset α → ℤ) :
    (∑ J ∈ I.powerset, (-1:ℤ)^(I.card-J.card) *
        (if ∀ j ∈ J, allowed j then value J else 0)) =
      (-1:ℤ)^(I.card-(I.filter allowed).card) *
        (∑ J ∈ (I.filter allowed).powerset,
          (-1:ℤ)^((I.filter allowed).card-J.card) * value J) := by
  classical
  let K := I.filter allowed
  have E : I.powerset.filter (fun J => ∀ j ∈ J, allowed j) = K.powerset := by
    ext J
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨hI,hA⟩ j hj
      apply Finset.mem_filter.mpr
      exact ⟨hI hj,hA j hj⟩
    · intro hJ
      exact ⟨fun j hj => (Finset.mem_filter.mp (hJ hj)).1,
        fun j hj => (Finset.mem_filter.mp (hJ hj)).2⟩
  have Hterm (J : Finset α) :
      (-1:ℤ)^(I.card-J.card) * (if ∀ j ∈ J, allowed j then value J else 0) =
        if ∀ j ∈ J, allowed j then (-1:ℤ)^(I.card-J.card) * value J else 0 := by split <;> simp
  simp_rw [Hterm]
  rw [← Finset.sum_filter,E,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hK : K.card ≤ I.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hJ' : J.card ≤ K.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
  rw [← mul_assoc,← pow_add]
  congr 2
  dsimp [K] at hK hJ'
  omega

#print axioms prune_ribbon_cuts
end KiwiLean.Wave50_8
