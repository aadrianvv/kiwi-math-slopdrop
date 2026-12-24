import KiwiLean.R403RidgeBalance
import KiwiLean.R403PhaseJump

/-! # R403 Part II §7: reflected ridge jumps force facet symmetry

The trace formulas refer to a fixed transverse space L, represented as
the kernel of a form on the kernel of the supporting normal. The two
reflected sections use the very same L and its Euclidean measure.

The analytic input here is a weighted signed jump on each patch-bearing
ridge. The geometric conclusions below do not assume these identities
for lower-dimensional supports, or assume any equality of ridge areas.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {c : E}

def ridgeSet (K : Set E) (f : E →L[ℝ] ℝ) (l : f.ker →L[ℝ] ℝ) (r : E) : Set l.ker :=
  {z | r + ((z : f.ker) : E) ∈ K}

def ridgeMass (K : Set E) (f : E →L[ℝ] ℝ) (l : f.ker →L[ℝ] ℝ) (r : E) :=
  volume.real (ridgeSet K f l r)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ridgeSet.compact (hc : IsCompact K) (f : E →L[ℝ] ℝ)
    (l : f.ker →L[ℝ] ℝ) (r : E) : IsCompact (ridgeSet K f l r) := by
  have he : ridgeSet K f l r = tangentSection (tangentSection K f r) l 0 := by
    ext z
    simp [ridgeSet,tangentSection]
  rw [he]
  exact tangentSection.compact (tangentSection.compact hc f r) l 0

theorem ridgeMass.tangent (K : Set E) (f : E →L[ℝ] ℝ) (l : f.ker →L[ℝ] ℝ)
    (p : E) (x : f.ker) :
    ridgeMass K f l (p+x) = volume.real (tangentSection (tangentSection K f p) l x) := by
  unfold ridgeMass
  congr 1
  ext u
  change p + (x:E) + ((u:f.ker):E) ∈ K ↔ p + ((x:E)+((u:f.ker):E)) ∈ K
  rw [add_assoc]

theorem ridgeMass.reflect (hc : IsCompact K) (hs : ∀ z, z ∈ K ↔ c+c-z ∈ K)
    (f : E →L[ℝ] ℝ) (l : f.ker →L[ℝ] ℝ) (r : E) :
    ridgeMass K f l (c+c-r) = ridgeMass K f l r := by
  have he : ridgeSet K f l (c+c-r) = (fun u : l.ker => -u) ⁻¹' ridgeSet K f l r := by
    ext z
    let x := ((z:f.ker):E)
    change c+c-r+x ∈ K ↔ r+(-x) ∈ K
    rw [show c+c-r+x = c+c-(r+(-x)) by abel]
    exact (hs _).symm
  rw [ridgeMass,ridgeMass,he,measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal ((Measure.measurePreserving_neg volume).measure_preimage
    (ridgeSet.compact hc f l r).measurableSet.nullMeasurableSet)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (a : Transfer.Action E μ)

/-- The weighted signed comparison for each oriented patch-bearing
ridge, using the original body's actual four closed sections. -/
def RidgeJumps (K : Set E) (c : E) : Prop :=
  ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, (∀ z ∈ K, f z ≤ f p) → Patch K f p →
    let V := tangentSection K f p
    ∀ l : f.ker →L[ℝ] ℝ, l ≠ 0 → ∀ x ∈ V, ∀ y ∈ V,
      (∀ z ∈ V, l x ≤ l z) → (∀ z ∈ V, l z ≤ l y) → Patch V l x →
      PhaseJump a (ridgeMass K f l (p+x)) (ridgeMass K f l (p+y))
        (ridgeMass K f l (c+c-(p+y))) (ridgeMass K f l (c+c-(p+x)))

variable [IsProbabilityMeasure μ] {a}

/-- Equation (5) and the reversibility of the supporting-section
comparison force central symmetry of every actual facet. -/
theorem symmetricFacets_of_ridgeJumps (hc : IsCompact K) (hk : Convex ℝ K)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hs : ∀ z, z ∈ K ↔ c+c-z ∈ K) (jump : RidgeJumps a K c) :
    SymmetricFacets K := by
  apply symmetricFacets_of_oneSided hc hk hV
  intro f hf p hp hm hpatch l hl x hx y hy hmin hmax hpatch'
  have h := jump f hf p hp hm hpatch l hl x hx y hy hmin hmax hpatch'
  rw [ridgeMass.reflect hc hs,ridgeMass.reflect hc hs,
    ridgeMass.tangent,ridgeMass.tangent] at h
  exact h.le measureReal_nonneg

end KiwiLean.R403
