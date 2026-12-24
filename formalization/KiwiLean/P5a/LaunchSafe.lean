import KiwiLean.P5a.LaunchAncestry

import Mathlib.Order.Interval.Finset.Nat

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

/-- The suffix geometry contract for a single chosen edge. The selector
itself only sees the sign word w. Earlier crossings have larger indices. -/
def controlled (R d C : ℝ) (N k : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ p : Proposal, live p →
    (((Finset.Ioo k N).filter (fun u => p ∈ threat R d N w k u)).card : ℝ) ≤
      C * (2+(p.1+p.2)/R) * (2+min p.1 p.2/R)^2

variable {d : ℝ} {w : ℕ → Bool}

/-- The entire word is covered, up to a null set, by safe launches
and the union of possible forebears. -/
theorem unsafe_cover (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (hk : k < N) (d : ℝ) (w : ℕ → Bool) :
    spells R N w ≤ᵐ[source π] selected R d N k w ∪
      (⋃ u ∈ Finset.Ioo k N, spells R N w ∩ {ω | ∃ i : ℕ, straddles R N u i ω ∧
        proposal i ω ∈ threat R d N w k u}) := by
  filter_upwards [terminates hp hr N,ae_all_iff.mpr (live_slot hp)] with ω ht hl
  intro hw
  obtain ⟨j,hj,hb,_⟩ := visit_site hw (stopping ht).1 (k+1) hk
  by_cases h : ready d (path R N j ω)
  · exact Or.inl (mem_iUnion.mpr ⟨j,⟨mem_iInter.mp hw j,hb,h⟩,hw⟩)
  obtain ⟨u,hu,hu',he⟩ := unsafe_ancestor hr hl hw ht hj hb h
  exact Or.inr (mem_iUnion₂.mpr ⟨u,Finset.mem_Ioo.mpr ⟨hu,hu'⟩,hw,he⟩)

end
end KiwiLean.P5a.Crossing.Dual.Launch