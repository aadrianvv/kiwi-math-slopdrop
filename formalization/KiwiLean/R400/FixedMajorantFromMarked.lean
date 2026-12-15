import KiwiLean.R400.FixedBoundaryConstants
import KiwiLean.R400.FixedBoundaryGrowth
import KiwiLean.R400.FixedMajorantFromBoundary
import KiwiLean.R400.FixedMarkedWinding

/-!
# The actual fixed-count §3 majorant from the density estimate (103)

No winding numbers, logarithmic factorization, angle, numerical
margin, harmonic extension or derivative cap are supplied. They are
constructed from the marked holomorphic function, the actual §2
critical-set alternative, and the pointwise Schwarz–Pick/Hempel
estimate (103) at radius 23. The latter comparison is external.
-/

namespace KiwiLean.R400.FixedMajorantFromMarked

open Set Metric Complex
open FixedBoundaryConstants FixedBoundaryGrowth FixedMajorantFromBoundary
open FixedMajorantFunction FixedLogDerivativeEstimates FixedMarkedFactorization FixedMarkedWinding
noncomputable section

/-- The only density input retained here, with the exact original
annular factor, Hempel constant, F=(f−1)/f and M=F'/F. -/
def Pointwise103 (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖=23 →
    23*‖markedM f z‖ ≤ annularB*(hempelK+|Real.log ‖transformedF f z‖|)

private theorem ring_point_inside {R : ℝ} (radius : 39<R) {z : ℂ} (circle : ‖z‖=23) :
    z ∈ ball (0:ℂ) R := by
  rw [mem_ball, dist_zero_right, circle]
  linarith

private theorem distinct_from_small {z u : ℂ} (circle : ‖z‖=23) (small : ‖u‖≤1) :
    z ≠ u := by
  intro e
  rw [e] at circle
  linarith

private theorem circle_F_analytic_nonzero {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) {z : ℂ} (circle : ‖z‖=23) :
    AnalyticAt ℂ (transformedF f) z ∧ transformedF f z ≠ 0 := by
  have zIn := ring_point_inside marks.radius circle
  have az := distinct_from_small circle marks.markA
  have bz := distinct_from_small circle marks.markB
  have cz := distinct_from_small circle marks.markC
  have fz : f z ≠ 0 := fun e => az ((marks.zeros z zIn).1 e)
  have fo : f z ≠ 1 := fun e => ((marks.ones z zIn).1 e).elim bz cz
  exact ⟨transformedF_analytic_at (marks.analytic z zIn) fz,
    div_ne_zero (sub_ne_zero.mpr fo) fz⟩

theorem majorant7_of_marked_data {R : ℝ} {f : ℂ → ℂ} {a b c x : ℂ} {critical : Bool}
    (marks : MarkedData R f a b c) (criticalData : CriticalData critical R f x)
    (comparison : Pointwise103 f) :
    ∃ (pole : ℂ) (L : ℂ → ℂ) (direction : ℂ),
      (critical=true → pole=x) ∧ AnalyticOnNhd ℂ L (ball (0:ℂ) R) ∧
      BoundaryInputs critical (markedM f) L direction a b c pole ∧
      MajorantAt23 (majorantW critical direction a b c pole) L
        (if critical then 868/100 else 1182/100) := by
  let pole : ℂ := if critical then x else 0
  have pole_eq (yes : critical=true) : pole=x := by simp [pole,yes]
  have pole_bound : ‖pole‖≤2 := by
    cases critical
    · norm_num [pole]
    · simpa [pole] using criticalData.small rfl
  have poleSimple (yes : critical=true) : deriv (deriv f) pole ≠ 0 := by
    rw [pole_eq yes]
    exact criticalData.simple yes
  have criticalAtPole : CriticalData critical R f pole := by
    refine ⟨fun _ => pole_bound, ?_, poleSimple⟩
    intro z hz
    rw [criticalData.zeros z hz]
    constructor
    · rintro ⟨yes, he⟩
      exact ⟨yes, he.trans (pole_eq yes).symm⟩
    · rintro ⟨yes, he⟩
      exact ⟨yes, he.trans (pole_eq yes)⟩
  obtain ⟨L, analyticL, eq5⟩ := exists_marked_log_factorization marks criticalAtPole
  obtain ⟨direction, unit, crossing⟩ := exists_unit_direction_of_marked_data marks
  have closed23 : closure (ball (0:ℂ) 23) ⊆ ball (0:ℂ) R := by
    rw [closure_ball _ (by norm_num : (23:ℝ) ≠ 0)]
    exact radius23_is_inside marks.radius
  have dL : DiffContOnCl ℂ L (ball (0:ℂ) 23) :=
    (analyticL.differentiableOn.mono closed23).diffContOnCl
  have deps : BoundaryInputs critical (markedM f) L direction a b c pole := by
    refine ⟨⟨unit, marks.markA, marks.markB, marks.markC, pole_bound⟩, dL, ?_, ?_⟩
    · intro z hz
      exact eq5 z (ring_point_inside marks.radius hz) (distinct_from_small hz marks.markA)
        (distinct_from_small hz marks.markB) (distinct_from_small hz marks.markC)
    · exact boundary107_of_pointwise annularB_pos hempelK_pos annularB_lt.le hempelK_lt.le unit crossing
        (fun z hz => (circle_F_analytic_nonzero marks hz).1.differentiableAt)
        (fun z hz => (circle_F_analytic_nonzero marks hz).2) comparison
  exact ⟨pole, L, direction, pole_eq, analyticL, deps, majorant7_of_boundary107 deps⟩

end
end KiwiLean.R400.FixedMajorantFromMarked
