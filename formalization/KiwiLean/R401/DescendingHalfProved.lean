import KiwiLean.R401.DescendingHalfRealization
import KiwiLean.R401.FirstDropClosedFormProved

/-!
# R401 §7: exact parity thresholds for a strictly descending first half

Necessity uses the actual last-pair bound and earlier strict steps.
The converse uses the true two-variable order ideal and one actual
tagged Artinian algebra, with pure-power padding for larger codimension.
Both statements concern the full Hilbert vector of a single algebra.
-/

namespace KiwiLean.R401.DescendingHalfProved

open Module FixedCodimension PencilNecessity
open FirstDropClosedFormProved DescendingHalfRealization

noncomputable section

universe u
variable {K : Type u} [Field K]

/-- For d≥4, the exact two parity thresholds characterize the codimensions
admitting a graded Artinian Gorenstein algebra with its entire first half
strictly descending. Every allowed larger codimension is actually realized. -/
theorem descending_half_exists_iff_parity {d n : ℕ} (socle : 4 ≤ d)
    (char : GoodCharacteristic K d) :
    (∃ h ∈ HilbertVectors K d n, ∀ r, 1 ≤ r → r < d/2 → h (r+1) < h r) ↔
      let f := d/2
      (if d % 2 = 0 then f^2+4*f+1 else f^2+5*f+3) ≤ n := by
  change _ ↔ parityMinimum d ≤ n
  constructor
  · rintro ⟨h, membership, descent⟩
    obtain ⟨value, W, actual⟩ := membership
    subst h
    let _ := W.ring
    let _ := W.algebra
    let _ := W.finite
    have actualDescent (t : ℕ) (t2 : 2 ≤ t) (tHalf : t ≤ d/2) :
        finrank K (W.source.piece t) < finrank K (W.source.piece (t-1)) := by
      change fullVector W t < fullVector W (t-1)
      have previous := descent (t-1) (by omega) (by omega)
      rwa [show t-1+1=t by omega] at previous
    have lower := descending_source_parity_lower char socle W.source W.artinian
      W.grading W.aboveTop actualDescent
    rwa [W.first] at lower
  · intro allowed
    exact realized_descending_half socle char
      ((descending_half_candidate_parity socle).le.trans allowed)

/-- In particular, the parity expression is the true least codimension. -/
theorem descending_half_parity_isLeast {d : ℕ} (socle : 4 ≤ d)
    (char : GoodCharacteristic K d) :
    IsLeast {n : ℕ | ∃ h ∈ HilbertVectors K d n,
      ∀ r, 1 ≤ r → r < d/2 → h (r+1) < h r} (parityMinimum d) := by
  refine ⟨(descending_half_exists_iff_parity socle char).mpr le_rfl, ?_⟩
  intro n realized
  exact (descending_half_exists_iff_parity socle char).mp realized

end

end KiwiLean.R401.DescendingHalfProved

#print axioms KiwiLean.R401.DescendingHalfProved.descending_half_exists_iff_parity
#print axioms KiwiLean.R401.DescendingHalfProved.descending_half_parity_isLeast
