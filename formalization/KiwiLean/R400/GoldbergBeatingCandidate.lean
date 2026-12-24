import KiwiLean.R400.GoldbergSmallUnitDiskCandidate
import KiwiLean.R400.GoldbergFixedMarkShape

/-!
# Literal handoff from a unit-disk competitor to the fixed-count proof

The paired branches describe the actual rescaled f or 1-f.
No minimizer, Schiffer datum, or extremal function is chosen.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergBeatingCandidate

open UpperExtremal GoldbergCandidateDilation GoldbergSmallUnitDiskCandidate
open GoldbergMarkingOrientation GoldbergFixedMarkShape FixedMarkedFactorization
noncomputable section

/-- Any actual candidate with marked radius below μ<1/39 gives the
existing distinct-mark input, or one simple zero and one double 1-point. -/
theorem beating_candidate_has_actual_fixed_mark_shape {μ : ℝ} {f : ℂ → ℂ} {marks : Finset ℂ}
    (analytic : AnalyticOnNhd ℂ f unitDisk)
    (exactMarks : ∀ a, a ∈ marks ↔ a ∈ unitDisk ∧ (f a = 0 ∨ f a = 1))
    (muSmall : μ < 1 / 39) (beats : markedRadius f < μ)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a)) :
    ∃ swap : Bool,
      let R := μ⁻¹
      let g := expand R (orientedFunction swap f)
      (∃ a b c, MarkedData R g a b c) ∨ (∃ a b, CoalescedOneData R g a b) := by
  obtain ⟨swap, _, large, hAnalytic, hMarks, strict, zeros, ones⟩ :=
    beating_candidate_enters_fixed_counts analytic exactMarks muSmall beats zeroPositive
      onePositive different
  exact ⟨swap, recover_fixed_mark_shape large hAnalytic hMarks
    (fun z hz => (strict z hz).le) zeros ones⟩

end
end KiwiLean.R400.GoldbergBeatingCandidate

#print axioms KiwiLean.R400.GoldbergBeatingCandidate.beating_candidate_has_actual_fixed_mark_shape
