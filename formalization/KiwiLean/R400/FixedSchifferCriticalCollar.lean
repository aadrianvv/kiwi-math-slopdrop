import KiwiLean.R400.FixedSchifferRawSplice
import KiwiLean.R400.FixedMarkedFactorization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith

/-!
# A mark-free noncritical transition ring exists around the actual pole

The given marks are simple, so a critical point is none of them.
The derivative is not identically zero, by the same simplicity.
The actual analytic identity theorem then isolates its zero.
Choose all nested radii with strict room, inside both neighborhoods
and the original disk. No collar geometry is assumed for the
single actual critical point.
-/

namespace KiwiLean.R400.FixedSchifferCriticalCollar

open Complex Filter Metric Set
open scoped Topology
open FixedMarkedFactorization FixedSchifferRawSplice
noncomputable section

theorem exists_collar_for_actual_critical {R : ℝ} {f : ℂ→ℂ} {a b c x : ℂ}
    (marks : MarkedData R f a b c) (xIn : x∈ball (0:ℂ) R) (critical : deriv f x=0) :
    ∃ (bump : ContDiffBump x) (r : ℝ),
      0<r ∧ r<bump.rIn ∧ ‖x‖+bump.rOut<R ∧
      closedBall x bump.rOut ⊆ ball (0:ℂ) R ∧
      (∀ z∈closedBall x bump.rOut, f z≠0 ∧ f z≠1) ∧
      ∀ z∈transition bump, deriv f z≠0 := by
  have noA : x≠a := by
    intro eq
    rw [eq] at critical
    exact marks.simpleA critical
  have noB : x≠b := by
    intro eq
    rw [eq] at critical
    exact marks.simpleB critical
  have noC : x≠c := by
    intro eq
    rw [eq] at critical
    exact marks.simpleC critical
  have omit0 : f x≠0 := fun h => noA ((marks.zeros _ xIn).1 h)
  have omit1 : f x≠1 := fun h => ((marks.ones _ xIn).1 h).elim noB noC
  have xBound : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  have aIn : a∈ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    linarith [marks.markA,marks.radius]
  obtain hLocal | isolated := ((marks.analytic x xIn).deriv).eventually_eq_zero_or_eventually_ne_zero
  · have all := marks.analytic.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_ball xIn hLocal
    exact (marks.simpleA (all aIn)).elim
  · have punctured : ∀ᶠ z in nhds x, z≠x → deriv f z≠0 :=
      eventually_nhdsWithin_iff.1 isolated
    have cF := (marks.analytic x xIn).continuousAt
    have close0 : ∀ᶠ z in nhds x, f z≠0 := cF.eventually (isOpen_ne.mem_nhds omit0)
    have close1 : ∀ᶠ z in nhds x, f z≠1 := cF.eventually (isOpen_ne.mem_nhds omit1)
    have together : {z : ℂ | (f z≠0 ∧ f z≠1) ∧ (z≠x → deriv f z≠0)} ∈ nhds x := by
      filter_upwards [close0,close1,punctured] with z z0 z1 dz
      exact ⟨⟨z0,z1⟩,dz⟩
    obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.1 together
    let L := min s (R-‖x‖)
    have Lpos : 0<L := lt_min sp (sub_pos.mpr xBound)
    let b : ContDiffBump x := ⟨L/4,L/2,by positivity,by linarith⟩
    let r := L/8
    have rpos : 0<r := by dsimp [r]; positivity
    have ineq₁ : r<b.rIn := by dsimp [r,b]; linarith
    have gap : ‖x‖+b.rOut<R := by
      dsimp [b]
      have h : L≤R-‖x‖ := min_le_right _ _
      linarith
    have outSmall : b.rOut<s := by
      dsimp [b]
      have h : L≤s := min_le_left _ _
      linarith
    refine ⟨b,r,rpos,ineq₁,gap,?_,?_,?_⟩
    · intro z hz
      rw [mem_ball,dist_zero_right]
      have bound : ‖z-x‖≤b.rOut := by simpa only [mem_closedBall,dist_eq_norm] using hz
      have tri := norm_add_le x (z-x)
      rw [add_comm x (z-x),sub_add_cancel] at tri
      linarith
    · intro z hz
      exact (small (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt outSmall))).1
    · intro z hz
      have zBall := mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt outSmall)
      have zNe : z≠x := by
        intro eq
        have d : dist z x=0 := by rw [eq,dist_self]
        exact hz.2 (mem_ball.mpr (d.trans_lt b.rIn_pos))
      exact (small zBall).2 zNe

end
end KiwiLean.R400.FixedSchifferCriticalCollar
