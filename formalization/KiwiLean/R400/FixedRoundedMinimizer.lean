import KiwiLean.R400.FixedRoundedThetaDensity
import KiwiLean.R400.FixedLocallyUnivalentMinimizer
import KiwiLean.R400.FixedAnnularSchwarzLift
import KiwiLean.R400.FixedMajorantFromHempel

/-!
# The fixed-count locally univalent exclusion with no density axiom

The exact modular reduction and theta tails prove a weaker rounded
target constant 11/2 directly. This suffices for the original (107):
the source annulus factor B is strictly below 2. Thus only the marked
holomorphic function and the actual no-better-competitor condition
remain in the locally univalent exclusion. Neither Hempel–Jenkins
as an external theorem nor Schiffer deformation is used in this branch.
-/

namespace KiwiLean.R400.FixedRoundedMinimizer

open Set Metric Complex Filter
open scoped Topology
open JacobiProduct ThetaLambdaLaw ThetaLambdaCovering
open FixedAnnularCoordinate FixedAnnularSchwarzLift FixedHalfPlaneSchwarz FixedBoundaryConstants
open FixedRoundedThetaDensity FixedThetaTargetChanges FixedBoundaryGrowth
open FixedMarkedFactorization FixedMarkedWinding FixedMajorantFromBoundary FixedMajorantFunction
open FixedMajorantFromHempel FixedRecenterCompetitor FixedMarkedResidueDerivation
open FixedLogDerivativeEstimates FixedUnivalentExclusion FixedLocallyUnivalentMinimizer
noncomputable section

/-- Original differential comparison with a proved rounded 11/2
target constant, rather than an external Hempel premise. -/
theorem pointwise_log_deriv_rounded {F : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ F sourceAnnulus)
    (omits : ∀ z ∈ sourceAnnulus, F z ≠ 0 ∧ F z ≠ 1)
    {z : ℂ} (circle : ‖z‖=23) :
    23*‖deriv F z/F z‖ ≤ annularB*((11/2)+|Real.log ‖F z‖|) := by
  have zIn : z ∈ sourceAnnulus := by
    change 1<‖z‖ ∧ ‖z‖<39
    rw [circle]
    norm_num
  have fnz := (omits z zIn).1
  have fpos := norm_pos_iff.mpr fnz
  obtain ⟨T,Ta,Tu,eq⟩ := exists_upper_lift_of_annular_map analytic omits
  let p := upperAtCircle z
  have pUp : p ∈ upper := upperAtCircle_upper circle
  have img : fromUpper p=z := fromUpper_at_circle circle
  have eqF : thetaLambda (T p)=F z := by rw [← img]; exact eq p pUp
  have schwarz : ‖deriv T p‖*p.im ≤ (T p).im :=
    halfPlane_deriv_norm Ta.differentiableOn Tu pUp
  have sourceGeometry : ‖deriv fromUpper p‖*p.im*annularB=23 := annular_density_identity circle
  have composeLeft : HasDerivAt (fun u => thetaLambda (T u))
      (deriv thetaLambda (T p)*deriv T p) p :=
    (thetaLambda_analyticAt (Tu p pUp)).differentiableAt.hasDerivAt.comp p
      (Ta p pUp).differentiableAt.hasDerivAt
  have composeRight : HasDerivAt (fun u => F (fromUpper u))
      (deriv F (fromUpper p)*deriv fromUpper p) p :=
    (analytic _ (fromUpper_in_annulus pUp)).differentiableAt.hasDerivAt.comp p
      (fromUpper_analytic pUp).differentiableAt.hasDerivAt
  have glue : (fun u => thetaLambda (T u)) =ᶠ[nhds p] (fun u => F (fromUpper u)) :=
    Filter.eventually_of_mem (isOpen_upper.mem_nhds pUp) (fun u h => eq u h)
  have derivativeEq :
      ‖deriv thetaLambda (T p)‖*‖deriv T p‖ = ‖deriv F z‖*‖deriv fromUpper p‖ := by
    have e := congrArg norm (composeLeft.deriv.symm.trans
      (glue.deriv_eq.trans composeRight.deriv))
    simpa only [norm_mul, img] using e
  have target := rounded_theta_density (Tu p pUp)
  unfold RoundedGood at target
  rw [eqF] at target
  have comparison : ‖deriv F z‖*(‖deriv fromUpper p‖*p.im) ≤
      ‖F z‖*((11/2)+|Real.log ‖F z‖|) := by
    calc
      _ = (‖deriv F z‖*‖deriv fromUpper p‖)*p.im := by ring
      _ = ‖deriv thetaLambda (T p)‖*(‖deriv T p‖*p.im) := by rw [← derivativeEq,mul_assoc]
      _ ≤ ‖deriv thetaLambda (T p)‖*(T p).im := mul_le_mul_of_nonneg_left schwarz (norm_nonneg _)
      _ ≤ _ := target
  rw [norm_div]
  calc
    _ = (annularB*(‖deriv F z‖*(‖deriv fromUpper p‖*p.im)))/‖F z‖ := by
      rw [← sourceGeometry]
      ring
    _ ≤ (annularB*(‖F z‖*((11/2)+|Real.log ‖F z‖|)))/‖F z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left comparison annularB_pos.le) fpos.le
    _ = _ := by field_simp [fpos.ne']


/-- The radius-23 comparison for the actual marked f. -/
theorem rounded_pointwise103 {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) (z : ℂ) (circle : ‖z‖=23) :
    23*‖markedM f z‖ ≤ annularB*((11/2)+|Real.log ‖transformedF f z‖|) := by
  obtain ⟨analytic,omits⟩ := transformedF_annular_map marks
  exact pointwise_log_deriv_rounded analytic omits circle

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

theorem majorant7_of_proved_density {R : ℝ} {f : ℂ → ℂ} {a b c x : ℂ} {critical : Bool}
    (marks : MarkedData R f a b c) (criticalData : CriticalData critical R f x) :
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
    · exact boundary107_of_pointwise (K:=11/2) annularB_pos (by norm_num) annularB_lt.le le_rfl unit crossing
        (fun z hz => (circle_F_analytic_nonzero marks hz).1.differentiableAt)
        (fun z hz => (circle_F_analytic_nonzero marks hz).2) (rounded_pointwise103 marks)
  exact ⟨pole, L, direction, pole_eq, analyticL, deps, majorant7_of_boundary107 deps⟩


/-- Original §5 exclusion for a normalized, distinct, locally
univalent minimizer, without any density or variation axiom. -/
theorem no_locally_univalent_distinct_minimizer {R : ℝ} {f : ℂ → ℂ}
    {a b c : ℂ} (marks : MarkedData R f a b c)
    (noCriticalPoint : ∀ z ∈ ball (0:ℂ) R, deriv f z ≠ 0)
    (minimum : NoBetterCompetitor R) : False := by
  have none : CriticalData false R f 0 := by
    refine ⟨?_,?_,?_⟩
    · intro h
      exact Bool.noConfusion h
    · intro z hz
      simp [noCriticalPoint z hz]
    · intro h
      exact Bool.noConfusion h
  obtain ⟨pole,L,direction,_,la,boundary,majorant⟩ :=
    majorant7_of_proved_density marks none
  have signed := signed_residues_of_boundary_factorization marks la boundary.factorization5
  have geometry := activeGeometry_of_no_better_competitor marks minimum
  exact no_univalent_of_majorant7_and_active_geometry signed.to_univalent
    marks.markA marks.markB marks.markC
    (by simpa only [Bool.false_eq_true,ite_false] using majorant) geometry

end
end KiwiLean.R400.FixedRoundedMinimizer
