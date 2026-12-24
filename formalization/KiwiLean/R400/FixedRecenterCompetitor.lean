import KiwiLean.R400.FixedDiskRecentering
import KiwiLean.R400.FixedMarkedFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recenter an actual holomorphic marked competitor

Precompose the actual f with the inverse disk automorphism; the new
function has precisely the moved marks, with simple multiplicities.
Thus no better holomorphic competitor implies no better admissible
center, without any singular variation. This supplies the locally
univalent active geometry directly from the original minimizer premise.
-/

namespace KiwiLean.R400.FixedRecenterCompetitor

open Set Metric Filter Complex
open scoped Topology
open FixedDiskRecentering FixedMarkedFactorization FixedUnivalentMarkTrigger
noncomputable section

private theorem diskMove_inverse_deriv_ne {R : ℝ} {d z : ℂ}
    (positive : 0<R) (dIn : ‖d‖<R) (zIn : ‖z‖<R) :
    deriv (diskMove R (-d)) (diskMove R d z) ≠ 0 := by
  let A := diskMove R d
  let B := diskMove R (-d)
  have zOn : z ∈ ball (0:ℂ) R := by simpa only [mem_ball,dist_zero_right] using zIn
  have identity : (fun u => B (A u)) =ᶠ[nhds z] id := by
    filter_upwards [isOpen_ball.mem_nhds zOn] with u hu
    have hu' : ‖u‖<R := by simpa only [mem_ball,dist_zero_right] using hu
    exact diskMove_left_inverse positive dIn hu'
  have dA := (diskMove_analytic_at positive dIn zIn).differentiableAt.hasDerivAt
  have negIn : ‖-d‖<R := by simpa only [norm_neg] using dIn
  have dB := (diskMove_analytic_at positive negIn (diskMove_norm_lt positive dIn zIn)).differentiableAt.hasDerivAt
  have chain : HasDerivAt (fun u => B (A u)) (deriv B (A z)*deriv A z) z := dB.comp z dA
  have prod := chain.deriv
  rw [identity.deriv_eq,deriv_id] at prod
  intro zero
  change deriv B (A z)=0 at zero
  rw [zero,zero_mul] at prod
  norm_num at prod

private theorem mark_inside {R : ℝ} {u : ℂ} (large : 39<R) (unit : ‖u‖≤1) :
    u ∈ ball (0:ℂ) R := by
  rw [mem_ball,dist_zero_right]
  linarith

theorem recentered_marked_data {R : ℝ} {f : ℂ → ℂ} {a b c d : ℂ}
    (marks : MarkedData R f a b c) (dIn : ‖d‖<R)
    (aBound : ‖diskMove R d a‖≤1) (bBound : ‖diskMove R d b‖≤1) (cBound : ‖diskMove R d c‖≤1) :
    MarkedData R (fun z => f (diskMove R (-d) z))
      (diskMove R d a) (diskMove R d b) (diskMove R d c) := by
  let A := diskMove R d
  let B := diskMove R (-d)
  have rp : 0<R := by linarith [marks.radius]
  have negIn : ‖-d‖<R := by simpa only [norm_neg] using dIn
  have aIn := mark_inside marks.radius marks.markA
  have bIn := mark_inside marks.radius marks.markB
  have cIn := mark_inside marks.radius marks.markC
  have norm_of_in {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : ‖z‖<R := by
    simpa only [mem_ball,dist_zero_right] using hz
  have Ain (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : A z ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    exact diskMove_norm_lt rp dIn (norm_of_in hz)
  have Bin (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : B z ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    exact diskMove_norm_lt rp negIn (norm_of_in hz)
  have inv (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : B (A z)=z :=
    diskMove_left_inverse rp dIn (norm_of_in hz)
  have rev (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : A (B z)=z := by
    simpa only [neg_neg] using diskMove_left_inverse rp negIn (norm_of_in hz)
  have preserved {z z' : ℂ} (hz : z ∈ ball (0:ℂ) R) (hz' : z' ∈ ball (0:ℂ) R)
      (hne : z ≠ z') : A z ≠ A z' := by
    intro e
    have ee := congrArg B e
    rw [inv z hz, inv z' hz'] at ee
    exact hne ee
  have eqAt (z u : ℂ) (hz : z ∈ ball (0:ℂ) R) (hu : u ∈ ball (0:ℂ) R) :
      B z=u ↔ z=A u := by
    constructor
    · intro e
      rw [← e,rev z hz]
    · intro e
      rw [e,inv u hu]
  have simpleAt (u : ℂ) (hu : u ∈ ball (0:ℂ) R) (ds : deriv f u ≠ 0) :
      deriv (fun z => f (B z)) (A u) ≠ 0 := by
    have ab := diskMove_analytic_at rp negIn (norm_of_in (Ain u hu))
    have df : DifferentiableAt ℂ f (B (A u)) := by
      rw [inv u hu]
      exact (marks.analytic u hu).differentiableAt
    have dp : HasDerivAt (fun z => f (B z))
        (deriv f (B (A u))*deriv B (A u)) (A u) :=
      df.hasDerivAt.comp (A u) ab.differentiableAt.hasDerivAt
    rw [dp.deriv,inv u hu]
    exact mul_ne_zero ds (diskMove_inverse_deriv_ne rp dIn (norm_of_in hu))
  refine ⟨marks.radius, ?_, aBound,bBound,cBound, preserved aIn bIn marks.ab,
    preserved aIn cIn marks.ac,preserved bIn cIn marks.bc,?_,?_,
    simpleAt a aIn marks.simpleA,simpleAt b bIn marks.simpleB,simpleAt c cIn marks.simpleC⟩
  · intro z hz
    exact (marks.analytic (B z) (Bin z hz)).comp (diskMove_analytic_at rp negIn (norm_of_in hz))
  · intro z hz
    change f (B z)=0 ↔ z=A a
    rw [marks.zeros (B z) (Bin z hz),eqAt z a hz aIn]
  · intro z hz
    change f (B z)=1 ↔ z=A b ∨ z=A c
    rw [marks.ones (B z) (Bin z hz),eqAt z b hz bIn,eqAt z c hz cIn]

/-- The actual §1 normalized no-better-holomorphic-competitor premise
is enough for ActiveGeometry, with no Schiffer theorem. -/
theorem activeGeometry_of_no_better_competitor {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c)
    (minimal : ∀ (g : ℂ → ℂ) (a' b' c' : ℂ), MarkedData R g a' b' c' →
      ‖a'‖<1 → ‖b'‖<1 → ‖c'‖<1 → False) :
    ActiveGeometry a b c := by
  let z : Fin 3 → ℂ := Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))
  have inside (i : Fin 3) : ‖z i‖≤1 := by
    fin_cases i
    · exact marks.markA
    · exact marks.markB
    · exact marks.markC
  have best (d : ℂ) (dIn : ‖d‖<R) : ∃ i, 1≤‖diskMove R d (z i)‖ := by
    by_contra! h
    have ha : ‖diskMove R d a‖<1 := h 0
    have hb : ‖diskMove R d b‖<1 := h 1
    have hc : ‖diskMove R d c‖<1 := h 2
    exact minimal _ _ _ _ (recentered_marked_data marks dIn ha.le hb.le hc.le) ha hb hc
  exact activeGeometry_of_minimum_center z inside (by linarith [marks.radius]) best

end
end KiwiLean.R400.FixedRecenterCompetitor
