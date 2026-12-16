import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Topology

/-! # R403 §6: intrinsic area balance and central symmetry

Both parallel supporting sections are measured in the same vector space,
the kernel of the supporting linear form. Equality is insensitive to the
choice of Haar normalization and to rescaling the normal.
-/
set_option autoImplicit false

open MeasureTheory Set

namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reflection about one common point preserves the body. -/
def CentrallySymmetric (K : Set E) : Prop :=
  ∃ c : E, ∀ x : E, x ∈ K ↔ c + c - x ∈ K

variable [MeasurableSpace E]

/-- Opposite supporting sections have equal codimension-one volume.
The statement includes lower-dimensional supporting sections, both of
whose masses must then vanish. -/
def BalancedSections (K : Set E) : Prop :=
  ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K,
    (∀ x ∈ K, f p ≤ f x) → (∀ x ∈ K, f x ≤ f q) →
    ∀ (μ : Measure f.ker), ∀ [μ.IsAddHaarMeasure],
      μ {v : f.ker | p + (v : E) ∈ K} = μ {v : f.ker | q + (v : E) ∈ K}

end KiwiLean.R403
