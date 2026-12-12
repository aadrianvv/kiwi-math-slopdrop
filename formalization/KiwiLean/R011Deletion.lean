import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace KiwiLean.R011

open Finset

variable {α : Type*} [DecidableEq α]

/-- Deleting a coordinate outside a fixed member does not change its intersection. -/
private theorem inter_erase_of_notMem {x : α} {a b : Finset α} (ha : x ∉ a) :
    a ∩ b.erase x = a ∩ b := by
  ext y
  simp only [mem_inter, mem_erase]
  exact ⟨fun ⟨hy, _, hb⟩ => ⟨hy, hb⟩,
    fun ⟨hy, hb⟩ => ⟨hy, fun h => ha (h ▸ hy), hb⟩⟩

private theorem eq_of_erase_eq {x : α} {a b : Finset α}
    (h : a.erase x = b.erase x) (hx : x ∈ a ↔ x ∈ b) : a = b := by
  ext y
  by_cases hy : y = x
  · subst y
    exact hx
  · simpa only [mem_erase, ne_eq, hy, not_false_eq_true, true_and] using (Iff.of_eq (congrArg (fun s : Finset α => y ∈ s) h))

/-- Keeping the members avoiding one coordinate and projecting the other family
    preserves the fixed cross-intersection. If at least half the first family
    avoids the coordinate, the new product loses at most a factor of two. -/
theorem delete_not_majority (A B : Finset (Finset α)) (x : α) (t : ℕ)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t)
    (hmaj : A.card ≤ 2 * (A.filter (fun a => x ∉ a)).card) :
    ∃ C D : Finset (Finset α),
      C ⊆ A ∧ D ⊆ B.image (fun b => b.erase x) ∧
      (∀ a ∈ C, x ∉ a) ∧ (∀ b ∈ D, x ∉ b) ∧
      (∀ a ∈ C, ∀ b ∈ D, (a ∩ b).card = t) ∧
      A.card * B.card ≤ 2 * (C.card * D.card) := by
  classical
  let C := A.filter (fun a => x ∉ a)
  let D := B.image (fun b => b.erase x)
  refine ⟨C, D, Finset.filter_subset _ _, Finset.Subset.rfl,
    fun a ha => (mem_filter.mp ha).2, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact Finset.notMem_erase x b
  · intro a ha b hb
    obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
    rw [inter_erase_of_notMem (mem_filter.mp ha).2]
    exact hcross a (mem_filter.mp ha).1 b0 hb0
  · by_cases he : ∃ a ∈ A, x ∈ a
    · obtain ⟨a, ha, hx⟩ := he
      have hinj : Set.InjOn (fun b : Finset α => b.erase x) (↑B : Set (Finset α)) := by
        intro b hb c hc h
        have hbc : (a ∩ b).erase x = (a ∩ c).erase x := by
          ext y
          simp only [mem_erase, mem_inter]
          have hy : (y ≠ x ∧ y ∈ b) ↔ (y ≠ x ∧ y ∈ c) := by
            simpa only [mem_erase] using (Iff.of_eq (congrArg (fun s : Finset α => y ∈ s) h))
          tauto
        have hx' : x ∈ a ∩ b ↔ x ∈ a ∩ c := by
          have hb' := hcross a ha b hb
          have hc' := hcross a ha c hc
          have hz := congrArg Finset.card hbc
          constructor
          · intro hmem
            by_contra hn
            rw [Finset.card_erase_of_mem hmem, Finset.erase_eq_of_notMem hn, hb', hc'] at hz
            have hp := Finset.card_pos.mpr ⟨x, hmem⟩
            rw [hb'] at hp
            omega
          · intro hmem
            by_contra hn
            rw [Finset.card_erase_of_mem hmem, Finset.erase_eq_of_notMem hn, hb', hc'] at hz
            have hp := Finset.card_pos.mpr ⟨x, hmem⟩
            rw [hc'] at hp
            omega
        exact eq_of_erase_eq h (by simpa only [mem_inter, hx, true_and] using hx')
      have hD : D.card = B.card := Finset.card_image_iff.mpr hinj
      rw [hD, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hmaj
    · have hC : C = A := by
        ext a
        simp only [C, mem_filter]
        exact ⟨And.left, fun ha => ⟨ha, fun hx => he ⟨a, ha, hx⟩⟩⟩
      let g : Finset α → Finset α × Bool := fun b => (b.erase x, decide (x ∈ b))
      have hinj : Set.InjOn g (↑B : Set (Finset α)) := by
        intro b _ c _ h
        exact eq_of_erase_eq (congrArg Prod.fst h) (by
          have hd := congrArg Prod.snd h
          change decide (x ∈ b) = decide (x ∈ c) at hd
          simpa only [decide_eq_decide] using hd)
      have hsub : B.image g ⊆ D ×ˢ (univ : Finset Bool) := by
        intro p hp
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem _ hb, mem_univ _⟩
      have hD := Finset.card_le_card hsub
      rw [Finset.card_image_iff.mpr hinj, card_product] at hD
      have hu : (univ : Finset Bool).card = 2 := by decide
      rw [hu] at hD
      rw [hC]
      calc
        A.card * B.card ≤ A.card * (D.card * 2) := Nat.mul_le_mul_left _ hD
        _ = 2 * (A.card * D.card) := by ac_rfl

/-- A counterexample on a minimal ground set must have strict majority at
every coordinate, in each family (apply the same statement with sides swapped).
The cap is doubled when the ground set gains a point. -/
theorem strict_majority_of_minimal
    (A B : Finset (Finset α)) (s : Finset α) (x : α) (t M : ℕ)
    (hA : ∀ a ∈ A, a ⊆ s) (hB : ∀ b ∈ B, b ⊆ s)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t)
    (hind : ∀ C D : Finset (Finset α),
      (∀ a ∈ C, a ⊆ s.erase x) → (∀ b ∈ D, b ⊆ s.erase x) →
      (∀ a ∈ C, ∀ b ∈ D, (a ∩ b).card = t) → C.card * D.card ≤ M)
    (hbad : 2 * M < A.card * B.card) :
    A.card < 2 * (A.filter (fun a => x ∈ a)).card := by
  by_contra hn
  have hc := Finset.card_filter_add_card_filter_not
    (s := A) (fun a : Finset α => x ∈ a)
  have hm : A.card ≤ 2 * (A.filter (fun a => x ∉ a)).card := by omega
  obtain ⟨C, D, hCA, hDB, hxC, hxD, hCD, hprod⟩ :=
    delete_not_majority A B x t hcross hm
  have hm' := hind C D (fun a ha y hy =>
    mem_erase.mpr ⟨fun he => hxC a ha (he ▸ hy), hA a (hCA ha) hy⟩)
    (fun b hb y hy => by
      obtain ⟨b0, hb0, rfl⟩ := mem_image.mp (hDB hb)
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hB b0 hb0 (mem_erase.mp hy).2⟩)
    hCD
  omega

#print axioms delete_not_majority
#print axioms strict_majority_of_minimal

end KiwiLean.R011
