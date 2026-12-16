import KiwiLean.R400.FixedAnnularSchwarzLift
import KiwiLean.R400.FixedMajorantFromMarked

/-!
# Fixed-count §3 from just the target hyperbolic density estimate

The exact F=(f−1)/f is a holomorphic map from the definite annulus
to the punctured plane. Consequently the checked half-plane proof
and genuine theta covering supply its whole Schwarz–Pick estimate
(103). The sole density input is Hempel–Jenkins on the actual theta
cover; the §2 critical-set alternative remains explicit.
-/

namespace KiwiLean.R400.FixedMajorantFromHempel

open Set Metric Complex
open FixedMarkedFactorization FixedMajorantFromMarked FixedAnnularCoordinate
open FixedAnnularSchwarzLift FixedMajorantFromBoundary FixedMajorantFunction
open FixedLogDerivativeEstimates
noncomputable section

theorem transformedF_annular_map {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) :
    AnalyticOnNhd ℂ (transformedF f) sourceAnnulus ∧
      ∀ z ∈ sourceAnnulus, transformedF f z ≠ 0 ∧ transformedF f z ≠ 1 := by
  have atPoint (z : ℂ) (hz : z ∈ sourceAnnulus) :
      z ∈ ball (0:ℂ) R ∧ f z ≠ 0 ∧ f z ≠ 1 := by
    have lo : 1<‖z‖ := hz.1
    have hi : ‖z‖<39 := hz.2
    have belongs : z ∈ ball (0:ℂ) R := by
      rw [mem_ball,dist_zero_right]
      exact hi.trans marks.radius
    have separate {w : ℂ} (h : ‖w‖≤1) : z ≠ w := by
      intro e
      rw [e] at lo
      exact (not_lt_of_ge h) lo
    refine ⟨belongs, ?_,?_⟩
    · intro zero
      exact separate marks.markA ((marks.zeros z belongs).1 zero)
    · intro one
      exact ((marks.ones z belongs).1 one).elim (separate marks.markB) (separate marks.markC)
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨inR,nz,_⟩ := atPoint z hz
    exact transformedF_analytic_at (marks.analytic z inR) nz
  · intro z hz
    obtain ⟨_,nz,no⟩ := atPoint z hz
    refine ⟨div_ne_zero (sub_ne_zero.mpr no) nz, ?_⟩
    intro eq
    have impossible := (div_eq_iff nz).1 eq
    rw [one_mul] at impossible
    exact one_ne_zero (by linear_combination -impossible)

theorem pointwise103_of_hempelTheta {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) (hempel : HempelThetaBound) :
    Pointwise103 f := by
  obtain ⟨analytic,omits⟩ := transformedF_annular_map marks
  intro z hz
  exact pointwise_log_deriv_of_hempel analytic omits hempel hz

theorem majorant7_of_hempelTheta {R : ℝ} {f : ℂ → ℂ} {a b c x : ℂ} {critical : Bool}
    (marks : MarkedData R f a b c) (criticalData : CriticalData critical R f x)
    (hempel : HempelThetaBound) :
    ∃ (pole : ℂ) (L : ℂ → ℂ) (direction : ℂ),
      (critical=true → pole=x) ∧ AnalyticOnNhd ℂ L (ball (0:ℂ) R) ∧
      BoundaryInputs critical (markedM f) L direction a b c pole ∧
      MajorantAt23 (majorantW critical direction a b c pole) L
        (if critical then 868/100 else 1182/100) :=
  majorant7_of_marked_data marks criticalData (pointwise103_of_hempelTheta marks hempel)

end
end KiwiLean.R400.FixedMajorantFromHempel
