import KiwiLean.R400.FixedSchifferActualSolve
import KiwiLean.R400.FixedSchifferAnchoredField
import KiwiLean.R400.FixedSchifferRawData
import KiwiLean.R400.FixedSchifferRoundMarks
import KiwiLean.R400.FixedSchifferCriticalCollar
import KiwiLean.R400.FixedSchifferOnePoleMinimizer
import Mathlib.Tactic.FinCases

/-!
# Actual Schiffer competitors for the original one-anchor stationarity proof

There is no supplied feasible-motion or normalized Beltrami-solve
hypothesis here. Given the simple marked data and its actual critical
anchor, choose a legitimate collar, take any real combination of the
allowed disk and pole fields, solve the supported splice, and preserve
the exact mark velocities. The final contradiction still assumes an
actual no-better minimum; attainment and the global comparison are
separate.
-/

namespace KiwiLean.R400.FixedSchifferActualFeasibility

open Complex Set Metric Filter
open scoped Topology ContDiff
open FixedMarkedFactorization FixedSchifferStationarity FixedSchifferAnchored
open FixedSchifferCriticalCollar FixedSchifferAnchoredField FixedSchifferExterior
open FixedSchifferRawSplice FixedSchifferRawData FixedSchifferRawMarks FixedSchifferRoundMarks
open FixedSchifferActualSolve FixedSchifferOnePoleMinimizer FixedLocallyUnivalentMinimizer

private theorem abs_lt_near {ε : ℝ} (ep : 0<ε) : ∀ᶠ t : ℝ in nhds (0:ℝ), |t|<ε := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) ep] with t ht
  simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using ht

private theorem markedData_initial {R : ℝ} {f : ℂ→ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) : MovingMarks R f (markTriple a b c) := by
  refine ⟨marks.analytic,?_,?_,marks.zeros,marks.ones,?_⟩
  · intro i
    rw [mem_ball,dist_zero_right]
    fin_cases i
    · exact marks.markA.trans_lt (by linarith [marks.radius])
    · exact marks.markB.trans_lt (by linarith [marks.radius])
    · exact marks.markC.trans_lt (by linarith [marks.radius])
  · intro i j eq
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (marks.ab eq).elim | exact (marks.ac eq).elim |
      exact (marks.bc eq).elim | exact (marks.ab eq.symm).elim |
      exact (marks.ac eq.symm).elim | exact (marks.bc eq.symm).elim
  · intro i
    fin_cases i
    · exact marks.simpleA
    · exact marks.simpleB
    · exact marks.simpleC

theorem actual_one_pole_feasible {R : ℝ} {f : ℂ→ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) : OnePoleFeasible R f (markTriple a b c) := by
  intro x xIn xCrit v hv
  obtain ⟨bump,r,rp,rSmall,gap,disk,noMarks,noCritical⟩ :=
    exists_collar_for_actual_critical marks xIn xCrit
  have field := anchored_field_removable_tangent rp xIn marks.analytic xCrit hv
  obtain ⟨E,ae,eValue⟩ := field.removable
  have Rpos : 0<R := by linarith [marks.radius]
  have outerGap : ‖x‖+r<R := by linarith [bump.rIn_lt_rOut]
  obtain ⟨C,ε,cp,ep,outer⟩ :=
    exists_adjusted_exterior_motion Rpos rp outerGap field.analytic field.tangent
  let V := exterior R r x
  have vOpen : IsOpen V := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have vClosed : V ⊆ closedExterior R r x :=
    inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall)
  have vDisk : V ⊆ ball (0:ℂ) R := inter_subset_left
  have incl : transition bump ⊆ V := by
    intro z hz
    exact ⟨disk hz.1,fun zz => hz.2 (mem_ball.mpr ((mem_closedBall.mp zz).trans_lt rSmall))⟩
  have vAway (z : ℂ) (hz : z∈V) : z≠x := by
    intro e
    exact hz.2 (e.symm ▸ mem_closedBall_self rp.le)
  have ext (t : ℝ) (ht : |t|<ε) :
      MapsTo (adjustedMotion C v t) V (ball (0:ℂ) R) ∧
      AnalyticOnNhd ℂ (fun z => f (adjustedMotion C v t z)) V := by
    refine ⟨outer t ht,?_⟩
    intro z hz
    exact (marks.analytic _ (outer t ht hz)).comp
      (adjustedMotion_analytic cp.le (field.analytic _ (vClosed hz)))
  obtain ⟨dRaw,dRawp,hRaw⟩ := exists_fixed_exterior_raw_splice bump rSmall disk marks.analytic ae
    eValue field.analytic ep ext noMarks noCritical
  have legal (t : ℝ) (ht : |t|≤ε/2) (z : ℂ) (hz : z∈V) :
      AnalyticAt ℂ f (adjustedMotion C v t z) :=
    marks.analytic _ (outer t (by linarith) hz)
  obtain ⟨A,d,dF,k,_,dp,solves⟩ := exists_quadratic_actual_splice_solutions bump cp.le Rpos
    (by positivity : 0<ε/2) vOpen incl (incl.trans vDisk) (marks.analytic.mono vDisk)
    (field.analytic.mono vClosed) (ae.mono vDisk)
    (fun z hz => eValue z (vDisk hz) (vAway z hz)) noCritical legal
  let initial := markedData_initial marks
  obtain ⟨p,p0,pDeriv,pMarks⟩ := exists_raw_splice_mark_motion bump cp.le rSmall initial field.analytic
    noMarks ((abs_lt_near ep).mono outer) ((abs_lt_near dRawp).mono (fun t ht => (hRaw t ht).2.1))
  apply exists_moving_marks_from_quadratic_solution Rpos initial.inDisk p0 pDeriv
    (fun t => ⟨(solves t).1,(solves t).2.1,(solves t).2.2.1,(solves t).2.2.2.1,
      (solves t).2.2.2.2.1,(solves t).2.2.2.2.2.1⟩) pMarks
  filter_upwards [abs_lt_near dRawp,abs_lt_near dp] with t tr ts
  exact ⟨(hRaw t tr).1.differentiableOn (by simp),(hRaw t tr).2.2,(solves t).2.2.2.2.2.2 ts⟩

/-- The distinct-mark branch of the normalized minimizer is genuinely
impossible once the actual minimizer premise holds. -/
theorem no_distinct_minimizer_actual_schiffer {R : ℝ} {f : ℂ→ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) (minimum : NoBetterCompetitor R) : False :=
  no_distinct_minimizer_of_one_pole_feasibility marks minimum (actual_one_pole_feasible marks)

end KiwiLean.R400.FixedSchifferActualFeasibility
