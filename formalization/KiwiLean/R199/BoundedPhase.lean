import KiwiLean.R199.PhaseCertificate
import KiwiLean.R199.ActiveMass

/-!
# Bounded active support for a dense equal-parity subset

The bound depends on the fixed density threshold, not on the
target tolerance. In particular it survives a stability limit.
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

private theorem certificate_dense {N : ℕ} {A : Finset ℕ}
    (sub : A ⊆ segment N) (large : 33/40*(N:ℝ) ≤ A.card)
    {f : Phase} {t : ℝ} (few : ((misses A f t).card:ℝ) ≤ 1/200*N) :
    DenseAt f N 1 t (18/100) := by
  have cover : bad f N 1 t ⊆ (segment N \ A) ∪ misses A f t := by
    intro n hn
    obtain ⟨le, off⟩ := mem_filter.mp hn
    rw [Nat.floor_natCast] at le
    rw [one_mul] at off
    by_cases keep : n ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨keep, off⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨le, keep⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  rw [card_sdiff_of_subset sub] at size
  have bound := Nat.cast_le (α := ℝ) |>.mpr size
  rw [Nat.cast_add, Nat.cast_sub (card_le_card sub), card_segment] at bound
  unfold DenseAt
  linarith

theorem bounded_phase :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ A ⊆ segment N, EqualParity A → 33/40*(N:ℝ) ≤ A.card →
        ∃ f : Phase, mass (activePrimes f N) ≤ C ∧
          ((misses A f (1/(log N)^6)).card:ℝ) ≤ ε*N := by
  obtain ⟨C, one, bound⟩ := active_mass_bound
  refine ⟨C, one, fun ε ep => ?_⟩
  filter_upwards [bound, phase_certificate 6 (lt_min ep (show 0 < (1:ℝ)/200 by norm_num))]
    with N lim cert
  intro A sub par large
  obtain ⟨f, few⟩ := cert A sub par
  refine ⟨f, lim f (certificate_dense sub large ?_), ?_⟩
  · exact few.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  · exact few.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

end
end KiwiLean.R199
