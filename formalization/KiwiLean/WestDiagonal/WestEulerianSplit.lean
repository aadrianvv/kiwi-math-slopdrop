import KiwiLean.WestDiagonal.WestSplitSum
import KiwiLean.WestDiagonal.WestEGF
import Mathlib.Data.Finset.Card

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators

local notation "R" => Polynomial ℝ
local notation "E" => eulerianDescentPoly

private theorem west_sum_toFinset {α : Type*} [DecidableEq α] {β : Type*}
    [AddCommMonoid β] {l : List α} (h : l.Nodup) (f : α → β) :
    (∑ a ∈ l.toFinset, f a) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha),List.map_cons,List.sum_cons,ih hl]

theorem westWordsFinset_sum (s : Finset Nat) :
    (∑ w ∈ westWordsFinset s, (X:R) ^ westDescents w) = E s.card := by
  let l := s.sort (· ≤ ·)
  have hl : l.Nodup := s.sort_nodup _
  have hn : l.permutations'.Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp (List.nodup_permutations _ hl)
  change (∑ w ∈ l.permutations'.toFinset, (X:R) ^ westDescents w) = E s.card
  rw [west_sum_toFinset hn]
  exact (westAlphabetPoly_eq hl).trans (congrArg E (s.length_sort _))

private theorem westWordsFinset_empty {w : List Nat} {s : Finset Nat}
    (h : w ∈ westWordsFinset s) : w = [] ↔ s.card = 0 := by
  have hS := (mem_westWordsFinset.mp h).2
  rw [← hS,Finset.card_eq_zero]
  simp

noncomputable def westBoundaryFactor (j : ℕ) : R := if j = 0 then 1 else X

theorem westEulerian_subset_recurrence {s : Finset Nat} {m : Nat}
    (hm : ∀ a ∈ s, a < m) :
    E (s.card+1) =
      ∑ u ∈ s.powerset, E u.card *
        (westBoundaryFactor (s.card-u.card) * E (s.card-u.card)) := by
  have hms : m ∉ s := fun h => (Nat.lt_irrefl _ (hm _ h))
  have HE := westWordsFinset_sum (insert m s)
  rw [Finset.card_insert_of_notMem hms] at HE
  rw [← HE,westSplit_sum _ hms]
  apply Finset.sum_congr rfl
  intro u hu
  have hs := Finset.mem_powerset.mp hu
  have hp := Finset.card_sdiff_of_subset hs
  calc
    _ = ∑ l ∈ westWordsFinset u, ∑ r ∈ westWordsFinset (s \ u),
          ((X:R)^westDescents l) * (westBoundaryFactor (s.card-u.card) * (X:R)^westDescents r) := by
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro r hr
      have hL : ∀ a ∈ l, a ≤ m := fun a ha =>
        (hm a (hs ((mem_westWordsFinset.mp hl).2 ▸ List.mem_toFinset.mpr ha))).le
      have hR : ∀ a ∈ r, a < m := fun a ha =>
        hm a ((Finset.mem_sdiff.mp ((mem_westWordsFinset.mp hr).2 ▸ List.mem_toFinset.mpr ha)).1)
      rw [westDescents_split_largest l r m hL hR,pow_add,pow_add,
        ← hp,westBoundaryFactor]
      simp only [← westWordsFinset_empty hr]
      by_cases he : r = [] <;> simp [he,mul_comm,mul_left_comm]
    _ = _ := by
      simp_rw [← Finset.mul_sum,westWordsFinset_sum,hp,← Finset.sum_mul]
      rw [westWordsFinset_sum]

theorem westEulerian_binomial_recurrence (n : ℕ) :
    E (n+1) =
      ∑ i ∈ Finset.range (n+1), (n.choose i : R) * E i *
        (westBoundaryFactor (n-i) * E (n-i)) := by
  let s := Finset.range n
  have E₀ : s.card = n := Finset.card_range n
  have hm : ∀ a ∈ s, a < n := fun _ h => Finset.mem_range.mp h
  have H := westEulerian_subset_recurrence hm
  rw [E₀] at H
  rw [H,← Finset.sum_fiberwise_of_maps_to
    (g := fun u : Finset Nat => u.card)
    (t := Finset.range (n+1))
    (fun u hu => Finset.mem_range.mpr (by
      have h := Finset.card_le_card (Finset.mem_powerset.mp hu)
      rw [E₀] at h
      omega))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.powersetCard_eq_filter]
  calc
    _ = ∑ _u ∈ s.powersetCard i, E i * (westBoundaryFactor (n-i) * E (n-i)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_powersetCard.mp hu).2]
    _ = _ := by simp [Finset.card_powersetCard,E₀,nsmul_eq_mul,mul_assoc]

#print axioms westEulerian_binomial_recurrence
end KiwiLean.Wave56_7
