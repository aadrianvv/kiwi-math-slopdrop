import KiwiLean.P11a.UpperProfiles
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Fixed-length covers for the upper-bound profiles. Padding with ones
gives one profile per family and avoids summing over choices of lengths. -/

namespace KiwiLean.P11a
open Finset Filter
open scoped BigOperators

/-- A variable-length list of factors fits a fixed number of slots when
the allowed choices include 1. -/
theorem mem_factorCover_replicate_append (F : ℕ → Finset ℕ) {S : Finset ℕ}
    (h1 : 1 ∈ S) {k : ℕ} {l : List ℕ} (hk : l.length ≤ k)
    (hl : ∀ a ∈ l, a ∈ S) {m n : ℕ} {tail : List FactorSlot}
    (hn : n ∈ factorCover F (m * l.prod) tail) :
    n ∈ factorCover F m (List.replicate k (S, 1) ++ tail) := by
  induction k generalizing m l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [he] using hn
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, factorCover]
    apply mem_biUnion.mpr
    cases l with
    | nil =>
      refine ⟨1, h1, ih (l := []) (by simp) (by simp) ?_⟩
      simpa using hn
    | cons a t =>
      refine ⟨a, hl a (by simp), ih (l := t) (by simpa using hk)
        (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ?_⟩
      simpa [mul_assoc] using hn

/-- Add one designated factor, including a squared factor for the
repetitions exception. -/
theorem mem_factorCover_cons_of_mem (F : ℕ → Finset ℕ) {s : FactorSlot}
    {a m n : ℕ} {tail : List FactorSlot} (ha : a ∈ s.1)
    (hn : n ∈ factorCover F (m * a ^ s.2) tail) :
    n ∈ factorCover F m (s :: tail) :=
  Finset.mem_biUnion.mpr ⟨a,ha,hn⟩

theorem slotMass_insert_one_le (S : Finset ℕ) :
    slotMass (insert 1 S, 1) ≤ 1 + slotMass (S, 1) := by
  unfold slotMass
  simp only [pow_one]
  by_cases h : 1 ∈ S
  · rw [insert_eq_of_mem h]; linarith
  · rw [sum_insert h]; norm_num

/-- The low-factor block can use all integers up to the size cutoff,
without an Euler product estimate for smooth numbers. -/
theorem lowSlotMass_le (y : ℕ) :
    slotMass (Icc 1 (y^12), 1) ≤ 1 + 12 * Real.log y := by
  unfold slotMass
  simp only [pow_one]
  calc
    _ = (harmonic (y^12) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log ((y^12 : ℕ) : ℝ) := harmonic_le_one_add_log _
    _ = _ := by rw [Nat.cast_pow, Real.log_pow]; norm_num

/-- Upper bounds for one designated factor and three independently padded
blocks. The marked factor can also represent the low block itself. -/
theorem markedProfile_card_le :
    ∀ᶠ z : ℝ in atTop, ∀ (x : ℕ) (s : FactorSlot) (A B C : Finset ℕ) (i j k : ℕ),
      (∀ a ∈ s.1, 0 < a) → (∀ a ∈ A, 0 < a) →
      (∀ a ∈ B, 0 < a) → (∀ a ∈ C, 0 < a) →
      ((factorCover (finalPrimeFibre x (z ^ (1 / 20 : ℝ))) 1
        (s :: (List.replicate i (A, 1) ++ List.replicate j (B, 1) ++
          List.replicate k (C, 1)))).card : ℝ) ≤
        (20 * (Real.log 4 + 1) * x / Real.log z) *
          (slotMass s * slotMass (A, 1)^i * slotMass (B, 1)^j * slotMass (C, 1)^k) := by
  filter_upwards [finalPrimeCover_card_le] with z hz x s A B C i j k hs hA hB hC
  let profile := s :: (List.replicate i (A, 1) ++ List.replicate j (B, 1) ++
    List.replicate k (C, 1))
  have hp : ∀ t ∈ profile, ∀ a ∈ t.1, 0 < a := by
    intro t ht a ha
    simp only [profile, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | (h | h) | h
    · exact hs a ha
    · obtain rfl := List.eq_of_mem_replicate h
      exact hA a ha
    · obtain rfl := List.eq_of_mem_replicate h
      exact hB a ha
    · obtain rfl := List.eq_of_mem_replicate h
      exact hC a ha
  have H := hz x profile hp
  simpa only [profile, List.map_cons, List.prod_cons, List.map_append,
    List.map_replicate, List.prod_append, List.prod_replicate, mul_assoc] using H

#print axioms mem_factorCover_replicate_append
#print axioms lowSlotMass_le
#print axioms markedProfile_card_le

end KiwiLean.P11a
