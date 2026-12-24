module

public import KiwiLean.S0714.Request
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace KiwiLean.S0714

set_option linter.style.haveILetI false

open Finset

theorem card_eq_two_le_of_pairwiseDisjoint {d : ℕ} (T : Fin d → Finset (Fin (d + 1)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hne : ∀ i, (T i).Nonempty) (i : Fin d) : (T i).card ≤ 2 := by
  have hdisj' : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint T := by
    intro j _ k _ hjk
    exact hdisj j k hjk
  have hcard := Finset.card_biUnion (s := univ) (t := T) hdisj'
  have htotal : ∑ j, (T j).card ≤ d + 1 := by
    rw [← hcard]
    simpa using (Finset.card_le_univ (univ.biUnion T))
  have hsplit := Finset.sum_erase_add univ (fun j => (T j).card) (mem_univ i)
  have hothers : (univ.erase i).card ≤ ∑ j ∈ univ.erase i, (T j).card := by
    simpa using (Finset.sum_le_sum (s := univ.erase i) (f := fun _ => 1)
      (g := fun j => (T j).card) (fun j _ => (card_pos.mpr (hne j))))
  have herase : (univ.erase i).card = d - 1 := by
    simp
  omega

theorem exists_large_fiber {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) {k : ℕ} (hk : 0 < k) (hcard : 2 * k ≤ Fintype.card α)
    (himg : (univ.image f).card ≤ 2) :
    ∃ c, k ≤ (univ.filter fun a => f a = c).card := by
  classical
  by_contra! h
  have hfiber (c : β) : (univ.filter fun a => f a = c).card + 1 ≤ k := by
    have hc := h c
    omega
  have hsum := Finset.sum_le_sum (s := univ.image f)
    (f := fun c => (univ.filter fun a => f a = c).card + 1) (g := fun _ => k)
    (fun c _ => hfiber c)
  have hle : (univ : Finset α).card + (univ.image f).card ≤ (univ.image f).card * k := by
    rw [Finset.card_eq_sum_card_image f univ]
    simpa [Finset.sum_add_distrib, Nat.nsmul_eq_mul, Nat.add_comm] using hsum
  have himg' := Nat.mul_le_mul_right k himg
  have hpos : 0 < (univ.image f).card := by
    have hα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    letI := hα
    apply Finset.card_pos.mpr
    apply Finset.image_nonempty.mpr
    exact univ_nonempty
  have hcard' : 2 * k ≤ (univ : Finset α).card := by
    simpa using hcard
  omega

theorem exists_monochromatic {α β : Type} [LinearOrder α] [Fintype α]
    [DecidableEq α] [DecidableEq β] (f : α → β) {k : ℕ} (hk : 0 < k)
    (hcard : 2 * k ≤ Fintype.card α) (himg : (univ.image f).card ≤ 2) :
    ∃ s : Fin k → α, StrictMono s ∧ ∃ c, ∀ i, f (s i) = c := by
  classical
  obtain ⟨c, hc⟩ := exists_large_fiber f hk hcard himg
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hc
  let e := t.orderIsoOfFin htcard
  refine ⟨fun i => (e i).val, ?_, c, ?_⟩
  · intro i j hij
    exact e.strictMono hij
  · intro i
    have hi : (e i).val ∈ t := (e i).property
    exact (Finset.mem_filter.mp (hts hi)).2

theorem exists_unused_color {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (h : Fintype.card α < Fintype.card β) : ∃ b, ∀ a, f a ≠ b := by
  classical
  have hcard : (univ.image f).card < (univ : Finset β).card := by
    calc
      (univ.image f).card ≤ (univ : Finset α).card := Finset.card_image_le
      _ = Fintype.card α := by simp
      _ < Fintype.card β := h
      _ = (univ : Finset β).card := by simp
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨b, fun a => ?_⟩
  intro hab
  apply hb
  rw [← hab]
  exact Finset.mem_image_of_mem f (mem_univ a)

end KiwiLean.S0714
