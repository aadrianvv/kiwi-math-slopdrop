import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import KiwiLean.R011Deletion

namespace KiwiLean.R011

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Count incidences between a subset and the members of a family. -/
theorem sum_inter_card (B : Finset (Finset α)) (u : Finset α) :
    (∑ x ∈ u, (B.filter (fun b => x ∈ b)).card) =
      ∑ b ∈ B, (u ∩ b).card := by
  have hi (b : Finset α) : u ∩ b = u.filter (fun x => x ∈ b) := by
    ext x
    simp
  simp only [hi, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- If every point of a nonempty subset is in a strict majority of members,
its size is less than twice any upper bound on the intersection sizes. -/
theorem card_lt_twice_of_majority (B : Finset (Finset α)) (u : Finset α) (K : ℕ)
    (hu : u.Nonempty)
    (hmaj : ∀ x ∈ u, B.card < 2 * (B.filter (fun b => x ∈ b)).card)
    (hK : ∀ b ∈ B, (u ∩ b).card ≤ K) :
    u.card < 2 * K := by
  have h₁ := Finset.sum_lt_sum_of_nonempty (s := u) hu hmaj
  have hconst : (∑ _x ∈ u, B.card) = u.card * B.card := by simp
  rw [hconst, ← Finset.mul_sum, sum_inter_card] at h₁
  have h₂ : (∑ b ∈ B, (u ∩ b).card) ≤ B.card * K := by
    calc
      _ ≤ ∑ _b ∈ B, K := Finset.sum_le_sum hK
      _ = _ := by simp
  by_contra hn
  have h₃ := Nat.mul_le_mul_right B.card (Nat.le_of_not_gt hn)
  have h₄ := Nat.mul_le_mul_left 2 h₂
  rw [Nat.mul_comm B.card K, ← Nat.mul_assoc] at h₄
  omega

/-- The ground-set bound used by the affine-slice and certificate arguments. -/
theorem ground_card_le_of_majorities (A B : Finset (Finset α)) (s : Finset α)
    (t : ℕ) (ht : 2 ≤ t) (hne : A.Nonempty)
    (hA : ∀ a ∈ A, a ⊆ s)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t)
    (hMA : ∀ x ∈ s, A.card < 2 * (A.filter (fun a => x ∈ a)).card)
    (hMB : ∀ x ∈ s, B.card < 2 * (B.filter (fun b => x ∈ b)).card)
    (hB : ∀ b ∈ B, b ⊆ s) :
    s.card ≤ 4 * t - 4 := by
  obtain ⟨a, ha⟩ := hne
  have ha_bound : a.card < 2 * t := by
    by_cases h : a.Nonempty
    · exact card_lt_twice_of_majority B a t h
        (fun x hx => hMB x (hA a ha hx)) (fun b hb => (hcross a ha b hb).le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty]
      omega
  have hb_bound : ∀ b ∈ B, b.card < 2 * t := by
    intro b hb
    by_cases h : b.Nonempty
    · exact card_lt_twice_of_majority A b t h (fun x hx => hMA x (hB b hb hx))
        (fun a ha => by rw [Finset.inter_comm, hcross a ha b hb])
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty]
      omega
  have hcompl : (s \ a).card < 2 * (t - 1) := by
    by_cases h : (s \ a).Nonempty
    · apply card_lt_twice_of_majority B (s \ a) (t - 1) h
        (fun x hx => hMB x (Finset.mem_sdiff.mp hx).1)
      intro b hb
      have hsub : (s \ a) ∩ b ⊆ b \ a := by
        intro x hx
        have hmem := Finset.mem_inter.mp hx
        exact Finset.mem_sdiff.mpr ⟨hmem.2, (Finset.mem_sdiff.mp hmem.1).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff, hcross a ha b hb] at hle
      have hb' := hb_bound b hb
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty]
      omega
  rw [Finset.card_sdiff_of_subset (hA a ha)] at hcompl
  have hle := Finset.card_le_card (hA a ha)
  omega

/-- A bound that at least doubles with each new coordinate need only be
proved for pairs with strict majorities on at most `4*t-4` coordinates. -/
theorem upper_bound_of_bounded_majorities (t : ℕ) (ht : 2 ≤ t)
    (cap : ℕ → ℕ) (hgrow : ∀ n, 2 * cap n ≤ cap (n + 1))
    (hsmall : ∀ (s : Finset α) (A B : Finset (Finset α)),
      s.card ≤ 4 * t - 4 →
      (∀ a ∈ A, a ⊆ s) → (∀ b ∈ B, b ⊆ s) →
      (∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t) →
      (∀ x ∈ s, A.card < 2 * (A.filter (fun a => x ∈ a)).card) →
      (∀ x ∈ s, B.card < 2 * (B.filter (fun b => x ∈ b)).card) →
      A.card * B.card ≤ cap s.card)
    (s : Finset α) (A B : Finset (Finset α))
    (hA : ∀ a ∈ A, a ⊆ s) (hB : ∀ b ∈ B, b ⊆ s)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t) :
    A.card * B.card ≤ cap s.card := by
  generalize he : s.card = n
  induction n using Nat.strong_induction_on generalizing s A B with
  | h n ih =>
    by_contra hbad
    have hc : cap s.card < A.card * B.card := by simpa [he] using Nat.lt_of_not_ge hbad
    have hne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty, zero_mul] at hc
      omega
    have step {X Y : Finset (Finset α)}
        (hX : ∀ a ∈ X, a ⊆ s) (hY : ∀ b ∈ Y, b ⊆ s)
        (hXY : ∀ a ∈ X, ∀ b ∈ Y, (a ∩ b).card = t)
        (hb : cap s.card < X.card * Y.card)
        (x : α) (hx : x ∈ s) :
        X.card < 2 * (X.filter (fun a => x ∈ a)).card := by
      have hcard := Finset.card_erase_of_mem hx
      have hlt : (s.erase x).card < n := by
        have hp := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have heq : (s.erase x).card + 1 = s.card := by omega
      have hle := hgrow (s.erase x).card
      rw [heq] at hle
      exact strict_majority_of_minimal X Y s x t (cap (s.erase x).card)
        hX hY hXY (fun C D hC hD hCD =>
          ih _ hlt (s := s.erase x) (A := C) (B := D) hC hD hCD rfl)
        (lt_of_le_of_lt hle hb)
    have hMA := step hA hB hcross hc
    have hMB := step hB hA
      (fun b hb a ha => by rw [Finset.inter_comm, hcross a ha b hb])
      (by simpa only [Nat.mul_comm B.card A.card] using hc)
    have hdim := ground_card_le_of_majorities A B s t ht hne hA hcross hMA hMB hB
    exact (not_lt_of_ge (hsmall s A B hdim hA hB hcross hMA hMB)) hc

/-- The actual central-binomial ACZ upper bound, written without fractions.
It suffices to check dimension-bounded pairs with all strict majorities. -/
theorem acz_upper_of_bounded_majorities (t : ℕ) (ht : 2 ≤ t)
    (hsmall : ∀ (s : Finset α) (A B : Finset (Finset α)),
      s.card ≤ 4 * t - 4 →
      (∀ a ∈ A, a ⊆ s) → (∀ b ∈ B, b ⊆ s) →
      (∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t) →
      (∀ x ∈ s, A.card < 2 * (A.filter (fun a => x ∈ a)).card) →
      (∀ x ∈ s, B.card < 2 * (B.filter (fun b => x ∈ b)).card) →
      A.card * B.card * 4 ^ t ≤ 2 ^ s.card * (2 * t).choose t)
    (s : Finset α) (A B : Finset (Finset α))
    (hA : ∀ a ∈ A, a ⊆ s) (hB : ∀ b ∈ B, b ⊆ s)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t) :
    A.card * B.card * 4 ^ t ≤ 2 ^ s.card * (2 * t).choose t := by
  let den : ℕ := 4 ^ t
  let cap : ℕ → ℕ := fun n => 2 ^ n * (2 * t).choose t / den
  have hd : 0 < den := by dsimp [den]; positivity
  have hg (n : ℕ) : 2 * cap n ≤ cap (n + 1) := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_assoc, pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  apply (Nat.le_div_iff_mul_le hd).1
  apply upper_bound_of_bounded_majorities t ht cap hg _ s A B hA hB hcross
  intro u C D hu hC hD hCD hMC hMD
  exact (Nat.le_div_iff_mul_le hd).2 (hsmall u C D hu hC hD hCD hMC hMD)

#print axioms ground_card_le_of_majorities
#print axioms upper_bound_of_bounded_majorities
#print axioms acz_upper_of_bounded_majorities

end KiwiLean.R011
