import KiwiLean.R400.WordFreeMarkingTransport
import KiwiLean.R400.GlobalWordReduction
import KiwiLean.R400.GoldbergMarkedFactorization
import KiwiLean.R400.GoldbergTraceTenWithStripBounds

/-!
# R400 §1: orient the original marked function, not just its matrix

A reflected target means the actual map 1 − f and exactly swaps its
zero and one multiplicities without moving any of the marked points.
A cyclic rotation means a real free homotopy of the original circle.
The finite certificate's signed trace is preserved separately.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergMarkingOrientation

open Set Metric unitInterval
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open GoldbergPullback GoldbergMarkedFactorization

noncomputable section

def orientedWord (swap : Bool) (word : Word) : Word :=
  if swap then switchWordValues word else word

def orientedFunction (swap : Bool) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if swap then 1 - f z else f z

theorem orientedFunction_analytic (swap : Bool) {f : ℂ → ℂ} {region : Set ℂ}
    (analytic : AnalyticOnNhd ℂ f region) : AnalyticOnNhd ℂ (orientedFunction swap f) region := by
  cases swap
  · exact analytic
  · intro z hz
    exact analyticAt_const.sub (analytic z hz)

private theorem one_minus_zero_iff (z : ℂ) : 1 - z = 0 ↔ z = 1 :=
  sub_eq_zero.trans eq_comm

private theorem one_minus_one_iff (z : ℂ) : 1 - z = 1 ↔ z = 0 := by
  constructor <;> intro h <;> linear_combination -h

theorem orientedFunction_same_marked_points (swap : Bool) (f : ℂ → ℂ) (z : ℂ) :
    (orientedFunction swap f z = 0 ∨ orientedFunction swap f z = 1) ↔ (f z = 0 ∨ f z = 1) := by
  cases swap
  · rfl
  · change (1 - f z = 0 ∨ 1 - f z = 1) ↔ _
    rw [one_minus_zero_iff, one_minus_one_iff, or_comm]

theorem orientedFunction_exact_marks (swap : Bool) {f : ℂ → ℂ} {region : Set ℂ}
    {marks : Finset ℂ}
    (exactMarks : ∀ z, z ∈ marks ↔ z ∈ region ∧ (f z = 0 ∨ f z = 1)) :
    ∀ z, z ∈ marks ↔ z ∈ region ∧
      (orientedFunction swap f z = 0 ∨ orientedFunction swap f z = 1) := by
  intro z
  rw [orientedFunction_same_marked_points]
  exact exactMarks z

theorem orientedFunction_annulus_omits (swap : Bool) {f : ℂ → ℂ}
    (omits : OmitsOnAnnulus f) : OmitsOnAnnulus (orientedFunction swap f) := by
  intro z lower upper
  exact not_or.mp ((orientedFunction_same_marked_points swap f z).not.mpr
    (not_or.mpr (omits z lower upper)))

private theorem one_minus_order (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderNatAt (fun a => 1 - f a) z = analyticOrderNatAt (fun a => f a - 1) z := by
  have eq : (fun a => 1 - f a) = -(fun a => f a - 1) := by
    funext a
    change 1 - f a = -(f a - 1)
    ring
  rw [eq]
  simp [analyticOrderNatAt]

private theorem one_minus_sub_one_order (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderNatAt (fun a => (1 - f a) - 1) z = analyticOrderNatAt f z := by
  have eq : (fun a => (1 - f a) - 1) = -f := by
    funext a
    change (1 - f a) - 1 = -f a
    ring
  rw [eq]
  simp [analyticOrderNatAt]

theorem orientedFunction_zeroMultiplicity (swap : Bool) (f : ℂ → ℂ) (z : ℂ) :
    goldbergZeroMultiplicity (orientedFunction swap f) z =
      if swap then goldbergOneMultiplicity f z else goldbergZeroMultiplicity f z := by
  cases swap
  · rfl
  · change goldbergZeroMultiplicity (fun a => 1 - f a) z = goldbergOneMultiplicity f z
    simp only [goldbergZeroMultiplicity, goldbergOneMultiplicity, one_minus_zero_iff, one_minus_order]

theorem orientedFunction_oneMultiplicity (swap : Bool) (f : ℂ → ℂ) (z : ℂ) :
    goldbergOneMultiplicity (orientedFunction swap f) z =
      if swap then goldbergZeroMultiplicity f z else goldbergOneMultiplicity f z := by
  cases swap
  · rfl
  · change goldbergOneMultiplicity (fun a => 1 - f a) z = goldbergZeroMultiplicity f z
    simp only [goldbergZeroMultiplicity, goldbergOneMultiplicity, one_minus_one_iff, one_minus_sub_one_order]

/-- Signed integer trace, not only its absolute value, is preserved
under the exact value switch and the exact cyclic rotation. -/
theorem oriented_representative_signedTrace (swap : Bool) (word : Word) (i : ℕ)
    {representative : Word} (rotation : rotate (orientedWord swap word) i = representative) :
    (wordMatrix representative).trace = (wordMatrix word).trace := by
  rw [← rotation, trace_rotate]
  cases swap
  · rfl
  · exact trace_switchValues word

/-- The new actual image loop is literally the value reflection
of the old one, without changing the parametrization of the source. -/
theorem originalImageLoop_reflected (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39))
    (omits : OmitsOnAnnulus f) (u : I) :
    originalImageLoop (orientedFunction true f) (orientedFunction_analytic true analytic)
      (orientedFunction_annulus_omits true omits) u = reflectTarget (originalImageLoop f analytic omits u) := by
  apply Subtype.ext
  rfl

/-- Follow the exact orientation and rotation chosen by the word
classifier. The final endpoint is the honest original circle of f
or 1 − f, rather than a fictitious loop with only the same trace. -/
def original_marking_for_oriented_representative
    (swap : Bool) (word representative : Word) (i : ℕ)
    (rotation : rotate (orientedWord swap word) i = representative)
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (omits : OmitsOnAnnulus f)
    (y : ℝ) (hy : 1 ≤ y)
    (marking : ClosedLoopHomotopy (wordLoop y hy word) (originalImageLoop f analytic omits)) :
    ClosedLoopHomotopy (wordLoop y hy representative)
      (originalImageLoop (orientedFunction swap f) (orientedFunction_analytic swap analytic)
        (orientedFunction_annulus_omits swap omits)) := by
  cases swap
  · exact rotate_word_free_marking y hy word representative i rotation marking
  · exact rotate_word_free_marking y hy (switchWordValues word) representative i rotation
      (reflect_word_free_marking y hy word marking (originalImageLoop_reflected f analytic omits))

/-- Direct handoff from the exact finite row. The returned Boolean
records whether to read the original holomorphic function or 1 − f;
the old finite marked set and the bound on its locations can be reused. -/
theorem original_free_marking_of_cyclic_data
    (word oriented representative : Word) {a b tr : ℤ}
    (orientation : oriented = word ∨ oriented = switchWordValues word)
    (row : GoldbergCyclicData oriented representative a b tr)
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (omits : OmitsOnAnnulus f)
    (y : ℝ) (hy : 1 ≤ y)
    (marking : ClosedLoopHomotopy (wordLoop y hy word) (originalImageLoop f analytic omits)) :
    ∃ swap : Bool, orientedWord swap word = oriented ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy representative)
        (originalImageLoop (orientedFunction swap f) (orientedFunction_analytic swap analytic)
          (orientedFunction_annulus_omits swap omits))) := by
  obtain ⟨i, _, rotation⟩ := row.rotation
  rcases orientation with original | reflected
  · refine ⟨false, original.symm, ⟨?_⟩⟩
    exact original_marking_for_oriented_representative false word representative i
      (by
        change rotate word i = representative
        simpa only [original] using rotation) f analytic omits y hy marking
  · refine ⟨true, reflected.symm, ⟨?_⟩⟩
    exact original_marking_for_oriented_representative true word representative i
      (by
        change rotate (switchWordValues word) i = representative
        simpa only [reflected] using rotation) f analytic omits y hy marking

end

end KiwiLean.R400.GoldbergMarkingOrientation
