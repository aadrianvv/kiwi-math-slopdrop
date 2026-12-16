import KiwiLean.R400.GoldbergClass
import KiwiLean.R400.GoldbergSmallUnitDiskCandidate

/-!
# Sharp unrestricted radius and equality from the comparison cover

Only competitors of marked radius at most 1/39 require the count
classification. Its output concerns the literal multiplicity sums,
so the reduction to the fixed problem does not assume a configuration
of distinct marked points. The converse includes membership of every
rotation, and of its complement, in the unrestricted class.
-/

namespace KiwiLean.R400.GoldbergSharp

open Set Metric UpperExtremal FixedOppositeCover FixedCountSharp
open GoldbergClass GoldbergMarkingOrientation GoldbergSmallUnitDiskCandidate
open GoldbergCountedOrders

variable {μ : ℝ} {h : ℂ → ℂ} (q : Pair μ h)
  (small : μ < 1 / 39) (cover : IsCoveringMap q.restrict)

include q small cover

theorem lower_and_equality {f : ℂ → ℂ} (e : Eligible f) :
    μ ≤ markedRadius f ∧ (markedRadius f = μ → Orbit f h) := by
  by_cases near : markedRadius f ≤ 1 / 39
  · obtain ⟨analytic, marks, exactMarks, zero, one, diff⟩ := e
    have counts := original_unit_disk_counts_of_small_radius analytic exactMarks near zero one diff
    obtain ⟨swap, zeros, ones⟩ := exists_fixed_counts_orientation counts
    obtain ⟨a, b, c, data⟩ := exact_of_sums (orientedFunction_analytic swap analytic)
      (orientedFunction_exact_marks swap exactMarks) zeros ones
    have radius := markedRadius_of_exact data
    rw [markedRadius_orientedFunction] at radius
    obtain ⟨lower, sharp⟩ := centered_classification q small cover data
    refine ⟨lower.trans_eq radius.symm, ?_⟩
    intro eq
    obtain ⟨u, unit, rotated⟩ := sharp.mp (radius.symm.trans eq)
    have identity (z : ℂ) (hz : z ∈ unitDisk) :
        orientedFunction swap f z = 1-h (u*z) := by
      exact rotated (show z ∈ FixedOppositeRemovableLift.unitDisk by
        rw [mem_ball, dist_zero_right]; exact hz)
    refine ⟨u, unit, ?_⟩
    cases swap
    · exact Or.inr fun z hz => identity z hz
    · left
      intro z hz
      have eq' : 1 - f z = 1 - h (u*z) := identity z hz
      exact sub_right_inj.mp eq'
  · have strict := small.trans (lt_of_not_ge near)
    exact ⟨strict.le, fun eq => (strict.ne' eq).elim⟩

theorem minimum : IsLeast radii μ := by
  refine ⟨⟨h, pair_attains q⟩, ?_⟩
  rintro _ ⟨f, eligible, rfl⟩
  exact (lower_and_equality q small cover eligible).1

theorem infimum : A₂ = μ := (minimum q small cover).csInf_eq

theorem extremizers (f : ℂ → ℂ) :
    (Eligible f ∧ markedRadius f = μ) ↔ Orbit f h := by
  constructor
  · rintro ⟨e, eq⟩
    exact (lower_and_equality q small cover e).2 eq
  · exact orbit_attains q

end KiwiLean.R400.GoldbergSharp
