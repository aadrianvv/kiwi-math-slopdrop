import P3aDyadicActualCover
import KiwiLean.P3aPlainCover

namespace KiwiLean.P3a
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

theorem dyadic_list_realization (L : List ℕ) (h : BooleanCover L) :
    ∃ A : Set ℕ, 0∈A ∧ ∀ n : ℕ, repCount dyadicWeights A n = 2^L.length ↔ cost L≤n := by
  obtain ⟨T,hT,hcomp⟩ := h
  let S : Set ℕ := {j | T j=1}
  let M := L.toFinset.sup id + 1
  have hm (j : ℕ) : Nat.card (NatCoverRep dyadicExponents S j)=1+L.count j := by
    rw [←coverMass_indicator_eq_card,dyadic_mass]
    have hi (k : ℕ) : (coverIndicator S k : ℤ)=T k := by
      rcases hT k with h | h <;> simp [coverIndicator,S,h]
    have H := hcomp j
    rw [←hi j,←hi (j-1),←hi (j-5)] at H
    exact_mod_cast H
  have hp (j : ℕ) : Nonempty (NatCoverRep dyadicExponents S j) := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    have hh := hm j
    have hz : Nat.card (NatCoverRep dyadicExponents S j)=0 := by simp
    rw [hz] at hh
    omega
  have htail (j : ℕ) (hj : M≤j) : j∉L := by
    intro hL
    have hl := Finset.le_sup (f := id) (List.mem_toFinset.mpr hL)
    change j≤L.toFinset.sup id at hl
    dsimp [M] at hj
    omega
  have hu (j : ℕ) (hj : M≤j) : Subsingleton (NatCoverRep dyadicExponents S j) := by
    apply (Nat.card_eq_one_iff_unique.mp ?_).1
    rw [hm,List.count_eq_zero_of_not_mem (htail j hj)]
  have he (j : ℕ) : Nat.card (NatCoverRep dyadicExponents S j)-1=L.count j := by rw [hm]; omega
  have hcopies : profileCopies M (fun j => L.count j) = (L : Multiset ℕ) := by
    ext j
    rw [profileCopies_count,Multiset.coe_count]
    split
    · rfl
    · symm; exact List.count_eq_zero_of_not_mem (htail j (by omega))
  have hs : (profileList M (fun j => L.count j)).length=L.length := by
    rw [←Multiset.coe_card,profileList,Multiset.sort_eq,hcopies,Multiset.coe_card]
  have hcost : cost (profileList M (fun j => L.count j))=cost L := by
    change (Multiset.map (fun j : ℕ => 2^j) (↑(profileList M (fun j => L.count j)) : Multiset ℕ)).sum =
      (Multiset.map (fun j : ℕ => 2^j) (↑L : Multiset ℕ)).sum
    rw [profileList,Multiset.sort_eq,hcopies]
  refine ⟨digitSet 2 S, ?_, ?_⟩
  · intro j _; simp [baseDigit]
  · intro n
    have H := repCount_plainCover_iff (by decide : 1<(2:ℕ)) M hp hu n
    simp only [plainCoverOnset,he,show (2:ℕ)-1=1 by decide,one_mul] at H
    rwa [←profileList_length,hs,←profileList_cost,hcost] at H

#print axioms dyadic_list_realization
end KiwiLean.P3a
