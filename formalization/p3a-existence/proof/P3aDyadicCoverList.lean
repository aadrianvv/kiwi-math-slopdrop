import CoverExcessAccounting
import P3aDyadicFiniteSelector
import Mathlib.Data.Multiset.Sort

namespace KiwiLean.P3a
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

def dyadicExponents : Finset ℕ := {0,1,5}

def profileCopies (N : ℕ) (g : ℕ → ℕ) : Multiset ℕ :=
  ∑ j ∈ Finset.range N,Multiset.replicate (g j) j

def profileList (N : ℕ) (g : ℕ → ℕ) : List ℕ :=
  (profileCopies N g).sort (·≤·)

theorem profileCopies_count (N : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    (profileCopies N g).count j = if j<N then g j else 0 := by
  classical
  simp [profileCopies,Multiset.count_sum',Multiset.count_replicate,eq_comm]

theorem profileList_count (N : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    (profileList N g).count j = if j<N then g j else 0 := by
  rw [←profileCopies_count,profileList, ←Multiset.coe_count, Multiset.sort_eq]

theorem profileList_length (N : ℕ) (g : ℕ → ℕ) :
    (profileList N g).length = ∑ j ∈ Finset.range N,g j := by
  rw [←Multiset.coe_card,profileList,Multiset.sort_eq]
  simp [profileCopies,Multiset.card_sum]

theorem dyadic_mass (g : ℕ → ℕ) (j : ℕ) :
    coverMass dyadicExponents g j =
     g j + (if 1≤j then g (j-1) else 0) + (if 5≤j then g (j-5) else 0) := by
  unfold coverMass dyadicExponents
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),Finset.sum_singleton]
  simp [Nat.add_assoc]

theorem dyadic_cover_of_mass {g m : ℕ→ℕ} (N : ℕ)
    (hbool : ∀ j, g j≤1) (hm : ∀ j, coverMass dyadicExponents g j=1+m j)
    (htail : ∀ j≥N,m j=0) :
    BooleanCover (profileList N m) := by
  refine ⟨fun j => (g j:ℤ),fun j => ?_,fun j => ?_⟩
  · have H := hbool j
    change (g j : ℤ)=0 ∨ (g j : ℤ)=1
    omega
  · rw [profileList_count]
    have H := hm j
    rw [dyadic_mass] at H
    by_cases hj : j<N
    · simp only [ite_eq_left hj]
      exact_mod_cast H
    · simp only [ite_eq_right hj]
      rw [htail j (by omega)] at H
      exact_mod_cast H

theorem dyadic_excess_min {E : ℕ} (h : IsCoverExcess dyadicExponents E) : 2≤E := by
  obtain ⟨T,N,hp,hu,hE⟩ := h
  let m j := Nat.card (NatCoverRep dyadicExponents T j)-1
  have hb (j : ℕ) : coverIndicator T j≤1 := by unfold coverIndicator; split <;> omega
  have hm (j : ℕ) : coverMass dyadicExponents (coverIndicator T) j=1+m j := by
    rw [coverMass_indicator_eq_card]
    let := natCoverRep_finite_of_finset dyadicExponents T j
    have := hp j
    have H : 0 < Nat.card (NatCoverRep dyadicExponents T j) := Nat.card_pos
    dsimp [m]
    omega
  have ht (j : ℕ) (hj : N≤j) : m j=0 := by
    have := hu j hj
    change Nat.card (NatCoverRep dyadicExponents T j)-1=0
    rw [Nat.card_of_subsingleton (Classical.choice (hp j))]
  have hc := dyadic_cover_of_mass N hb hm ht
  have he : (profileList N m).length = E := (profileList_length N m).trans hE.symm
  cases hL : profileList N m with
  | nil => exact False.elim (no_cover_zero (hL ▸ hc))
  | cons a t =>
    cases t with
    | nil => exact False.elim (no_cover_one a (hL ▸ hc))
    | cons b tail => rw [hL] at he; simp at he; omega

#print axioms dyadic_excess_min
end KiwiLean.P3a
