import KiwiLean.R398.Dec25CenteredMove
import KiwiLean.R398.Dec25StripCriterion
import KiwiLean.R398.RSWAnnularProbability
namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem critical_centered_annularSearch :
    ∃ p : ℝ, 0 < p ∧ ∀ (c : Site) (n : ℕ), 20 ≤ n → p ≤ (siteLaw critical).real (centeredTrialSuccess c n) := by
  obtain ⟨_,rs⟩ := RingRSW.assemble_stripRSW
  obtain ⟨p,hp⟩ := rs.annularSearch
  exact ⟨p,hp.pos,fun c n hn => hp.centered_lower c hn⟩

#print axioms critical_centered_annularSearch
end
end KiwiLean.R398.Arm
