import KiwiLean.R199.DyadicWords
import KiwiLean.R199.LightWords
import KiwiLean.R199.PhaseProducts

/-!
# Rounding on the active support

Once the word length and alphabet size are fixed, choose the
uniform relation threshold. Heavy clusters have smaller radius
so that replacing each letter by its center stays within that
threshold. Every missed short word has a distinguished light
letter and hence belongs to the counted loss.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def Phase.IsDyadic (g : Phase) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, g.value n ^ (2^r : ℕ) = 1

def Phase.support (g : Phase) (N : ℕ) :=
  (Nat.primesLE N).filter fun p => g.value p ≠ 1

def Phase.target (g : Phase) (N : ℕ) :=
  (segment N).filter fun n => g.value n = -1

namespace Dyadic

private theorem close_centers {M K : ℕ} {f : Phase} {t : ℝ} (tp : 0 < t)
    {z : Fin M → Circle} {label : ℕ → Fin M} {w : List ℕ}
    (len : w.length ≤ K) (near : ‖1 + (w.map f.value).prod‖ ≤ t)
    (close : ∀ p ∈ w, ‖f.value p - (z (label p) : ℂ)‖ ≤ t) :
    ‖1 + ((w.map label).map (fun i => (z i : ℂ))).prod‖ ≤ ((K:ℝ)+1)*t := by
  rw [List.map_map]
  have ug (p : ℕ) : ‖((fun i => (z i : ℂ)) ∘ label) p‖ = 1 := Circle.norm_coe _
  exact (Phase.near_transfer near (Phase.product_error f.unit ug w close)).trans
    (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr len) tp.le])

/-- The order exponent is not required to be uniform. The new
nonidentity primes are contained in the old active set. -/
theorem round (M K : ℕ) (mp : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ ∀ (f : Phase) (P : Finset ℕ) (η : ℝ), 0 < η →
    mass P ≤ M*η → ∃ U ⊆ P, Light f U t η ∧ ∃ g : Phase, g.IsDyadic ∧
      (∀ N : ℕ, g.support N ⊆ P) ∧
      ∀ n : ℕ, (primeWord P n).length ≤ K →
        ‖1 + ((primeWord P n).map f.value).prod‖ ≤ t →
        (∀ p ∈ primeWord P n, p ∉ U) → g.value n = -1 := by
  obtain ⟨s, sp, all⟩ := uniform M K
  let t := s / ((K:ℝ)+1)
  have tp : 0 < t := by unfold t; positivity
  refine ⟨t, tp, ?_⟩
  intro f P η ep m
  obtain ⟨U, usub, light, z, keep⟩ := clusters f t ep M m
  obtain ⟨r, h, rp, roots, exactWords⟩ := all z
  have good (p : ℕ) : ∃ i : Fin M, p ∈ P → p ∉ U → ‖f.value p - (z i:ℂ)‖ ≤ t := by
    by_cases mem : p ∈ P ∧ p ∉ U
    · obtain ⟨i, hi⟩ := keep p mem.1 mem.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨⟨0, mp⟩, fun hp np => (mem ⟨hp, np⟩).elim⟩
  choose label close using good
  let a := h ∘ label
  have root (p : ℕ) : a p ^ (2^r : ℕ) = 1 := roots _
  have unit (p : ℕ) : ‖a p‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2^r, by positivity, root p⟩).norm_eq_one
  refine ⟨U, usub, light, Phase.extend P a unit, ⟨r, rp, Phase.extend_root root⟩, ?_, ?_⟩
  · intro N p hp
    obtain ⟨mem, ne⟩ := mem_filter.mp hp
    rw [Phase.extend_prime (Nat.prime_of_mem_primesLE mem)] at ne
    exact of_not_not fun h => ne (ite_eq_right h)
  intro n len near clean
  have centers := close_centers tp (z := z) (label := label) (f := f) len near
    (fun p hp => close p (mem_primeWord.mp hp).2 (clean p hp))
  have ts : ((K:ℝ)+1)*t = s := mul_div_cancel₀ _ (by positivity)
  rw [ts] at centers
  have eq := exactWords _ (by rwa [List.length_map]) centers
  rw [List.map_map] at eq
  exact eq

end Dyadic
end
end KiwiLean.R199
