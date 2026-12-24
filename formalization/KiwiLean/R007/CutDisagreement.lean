import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.SymmDiff
import Mathlib.Tactic.Linarith
/-! An arbitrary barrier perturbation is contained in the two scalar endpoint levels. -/
set_option autoImplicit false
namespace KiwiLean.R007.Gaussian
open Set
open scoped symmDiff

theorem cut_disagreement {ι Ω : Type} (X : ι → Ω → ℝ) (b f : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hb : ∀ q, |b q-f q| ≤ u) :
    ({w | ∀ q, X q w ≤ b q} ∆ {w | ∀ q, X q w ≤ f q}) ⊆
      {w | ∀ q, X q w ≤ f q+u} \ {w | ∀ q, X q w ≤ f q+(-u)} := by
  rintro w (h|h)
  · refine ⟨fun q => (h.1 q).trans (by linarith [(abs_le.mp (hb q)).2]),?_⟩
    intro low; exact h.2 (fun q => (low q).trans (by linarith))
  · refine ⟨fun q => (h.1 q).trans (by linarith),?_⟩
    intro low; exact h.2 (fun q => (low q).trans (by linarith [(abs_le.mp (hb q)).1]))
#print axioms cut_disagreement
end KiwiLean.R007.Gaussian
