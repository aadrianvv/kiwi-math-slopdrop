module

public import KiwiLean.Wave56_7Ratios
public import KiwiLean.Wave56_7Bounds
import Mathlib.Tactic.Linarith

/-! The uniform analytic comparison for symmetric interlacing poles. -/

@[expose] public section
namespace KiwiLean.Wave56_7

/-- On the nonnegative half of the Cayley interval, the logarithmic derivative
    square sum dominates both weighted neighboring ratios. -/
theorem paired_comparison {m r : ℝ} (A : PairedResidues m) (hm : 128 ≤ m)
    (hr : 0 ≤ r) (hrlt : r < 1) (hne : ∀ p ∈ A.poles, r ≠ p)
    (hzero : A.hasZero = true → r ≠ 0) :
    13/3 + 5*m*r*A.ratioQ r + correctionC m r*A.ratioR r <
      (1-r^2)*A.sumSquares r + 2 + 4*r^2/(1-r^2) := by
  have hm₁ : 1 < m := by linarith
  have hS := A.sumSquares_lower hr hrlt.le hne hzero
  by_cases hr₂ : r^2 ≤ 1/2
  · exact inner_comparison hm hr hr₂ hS
      (A.inner_ratioQ hm hr hrlt.le hr₂ hne hzero) (A.inner_ratioR hm₁)
  · have hr₂' : 1/2 ≤ r^2 := (lt_of_not_ge hr₂).le
    by_cases hbelow : ∃ p ∈ A.poles, p < r
    · have hc := correctionC_outer hm hr hr₂' hrlt
      obtain ⟨δ, hδ, hδr, hS', hQ, hR⟩ :=
        A.outer_ratios_nonempty hm₁ hr hrlt.le hne hzero hbelow hc.1.le hc.2
      exact outer_comparison_nonempty hm hr hr₂' hrlt hδ hδr hS' hQ hR
    · have hall : ∀ p ∈ A.poles, r ≤ p := by
        intro p hp
        exact le_of_not_gt (fun h => hbelow ⟨p, hp, h⟩)
      obtain ⟨hQ, hR⟩ := A.outer_ratios_empty (by linarith) hr hne hall
      exact outer_comparison_empty hm hr hr₂' hrlt hS hQ hR

end KiwiLean.Wave56_7

#print axioms KiwiLean.Wave56_7.paired_comparison
