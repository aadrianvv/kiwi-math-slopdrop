import KiwiLean.R398.CardyCauchyCorrection
import KiwiLean.R398.CardySlopeRecovery

/-! Composition of the native area correction with the physical
derivative estimate (6). The inputs are a literal piecewise
affine primitive and its stated local fit, not a separate
holomorphic-approximation hypothesis. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory Real
noncomputable section

theorem corrected_observable_power {G g : ℂ → ℂ} {U vertices : Set ℂ}
    {m ξ b c L E T : ℝ} (one : 1 ≤ m) (ξp : 0 < ξ) (ξs : ξ ≤ 1) (bs : b ≤ ξ/20)
    (cp : 0 < c) (Lp : 0 ≤ L) (Ep : 0 ≤ E) (Tp : 0 < T)
    (ho : IsOpen U) (hc : ContinuousOn G U) (vertices_ct : vertices.Countable)
    (gm : Measurable g) (cells : LocalAffineCells U vertices G g) :
    let R := T*m^(1+2*b)
    let r := m^(1-ξ/2)
    let d := c*m^(1-2*b)
    U ⊆ ball 0 R →
    (∀ w ∉ ball (0:ℂ) R, g w=0) →
    (∀ w, ‖g w‖ ≤ E*d^(-ξ)) →
    DifferentiableOn ℂ (deriv (cauchyCorrect G g)) U ∧
      ∀ {z slope : ℂ}, closedBall z r ⊆ U →
        (∀ w ∈ sphere z r, ‖G w-G z-(w-z)*slope‖ ≤ r*(L*(r/d)^ξ)) →
        ‖deriv (cauchyCorrect G g) z - slope‖ ≤ (L+4*T*E)*c^(-ξ)*m^(-(ξ^2/4)) := by
  intro R r d bounded support bound
  have mp := lt_of_lt_of_le zero_lt_one one
  have Rp : 0 < R := mul_pos Tp (rpow_pos_of_pos mp _)
  obtain ⟨analytic, uniform⟩ := cauchyCorrect_uniform Rp bounded ho hc vertices_ct gm bound support cells
  refine ⟨analytic.deriv ho,?_⟩
  intro z slope closedIn loc
  have hol : DiffContOnCl ℂ (cauchyCorrect G g) (ball z r) := DiffContOnCl.mk_ball
    (analytic.mono (ball_subset_closedBall.trans closedIn)) (analytic.continuousOn.mono closedIn)
  have corr (w : ℂ) (hw : w ∈ sphere z r) :
      ‖cauchyCorrect G g w-G w‖ ≤ (4*T*E)*m^(1+2*b)*d^(-ξ) := by
    have H := uniform w (closedIn (sphere_subset_closedBall hw))
    convert H using 1
    change 4*T*E*m^(1+2*b)*d^(-ξ) = 4*(T*m^(1+2*b))*(E*d^(-ξ))
    ring
  exact cauchy_slope_power one ξp ξs bs cp Lp (by positivity) hol loc corr

#print axioms corrected_observable_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

