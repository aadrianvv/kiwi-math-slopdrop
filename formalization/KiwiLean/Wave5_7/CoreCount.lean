import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace KiwiLean.Wave5_7
open Finset

variable {T : Type*} [DecidableEq T]

def activeChildren (parent : T → T) (active : Finset T) (root t : T) : Finset T :=
  (active.erase root).filter (fun u => parent u = t)

def activeCore (parent : T → T) (active homes : Finset T) (root : T) : Finset T :=
  homes ∪ (active \ homes).filter (fun t => 2 ≤ (activeChildren parent active root t).card)

theorem activeChildren_sum (parent : T → T) (active : Finset T) (root : T)
    (hclosed : ∀ t ∈ active.erase root, parent t ∈ active)
    (hr : root ∈ active) :
    ∑ t ∈ active, (activeChildren parent active root t).card = active.card-1 := by
  unfold activeChildren
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem hclosed,
    Finset.card_erase_of_mem hr]

theorem activeCore_card_le (parent : T → T) (active homes : Finset T) (root : T)
    (hh : homes ⊆ active) (hr : root ∈ homes)
    (hclosed : ∀ t ∈ active.erase root, parent t ∈ active)
    (hleaf : ∀ t ∈ active \ homes, 1 ≤ (activeChildren parent active root t).card) :
    (activeCore parent active homes root).card ≤ 2 * homes.card - 1 := by
  classical
  let other := active \ homes
  let branch := other.filter fun t => 2 ≤ (activeChildren parent active root t).card
  have H (t : T) (ht : t ∈ other) : 1 + (if t ∈ branch then 1 else 0) ≤
      (activeChildren parent active root t).card := by
    by_cases h : t ∈ branch
    · have h' := (Finset.mem_filter.mp h).2
      simpa only [ite_eq_left h] using h'
    · simpa only [ite_eq_right h, Nat.add_zero] using hleaf t ht
  have hother : other ⊆ active := Finset.sdiff_subset
  have hB : branch ⊆ other := Finset.filter_subset _ _
  have hs := Finset.sum_le_sum H
  have hs' : other.card + branch.card ≤ ∑ t ∈ other, (activeChildren parent active root t).card := by
    simpa [Finset.sum_add_distrib,Finset.sum_ite,hB,Finset.inter_eq_right.mpr hB] using hs
  have HM := (hs'.trans (Finset.sum_le_sum_of_subset hother)).trans_eq
    (activeChildren_sum parent active root hclosed (hh hr))
  have hone : 1 ≤ active.card := Finset.card_pos.mpr ⟨root,hh hr⟩
  have Hcore : (activeCore parent active homes root).card = homes.card + branch.card := by
    unfold activeCore
    rw [Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun t ht hb => (Finset.mem_sdiff.mp (hB hb)).2 ht
  have hO : other.card = active.card - homes.card := Finset.card_sdiff_of_subset hh
  have hcmp := Finset.card_le_card hh
  rw [hO] at HM
  rw [Hcore]
  omega

#print axioms activeCore_card_le
end KiwiLean.Wave5_7
