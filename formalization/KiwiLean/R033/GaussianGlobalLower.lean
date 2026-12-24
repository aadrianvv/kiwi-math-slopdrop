import KiwiLean.R033.GaussianFivePieces
import KiwiLean.R033.GaussianCapsEndpoint
import KiwiLean.R033.NoTouch

/-! All-real-line finite-to-stationary lower bound for the actual centered
Gaussian Kac polynomial. A fixed positive constant multiplies the fourth power
of stationary sech survival at log((2+r)/r), with r of exact order 1/n.
This is one-sided and not a leading equivalent or a non-Gaussian bulk result. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real Filter KiwiLean.P4b
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}

theorem gaussian_avoidance_lower (h:NormalCoeffs a μ) (L:PathLaw stationary):
    ∀ᶠ m:ℕ in atTop,
      let r:ℝ:=(parityMass/16)/((2*m:ℕ)+1)
      (parityMass/4)*survival L.samples L.μ (log ((2+r)/r))^4 ≤
        μ.real {ω|Avoid (kac (2*m+1) (fun j=>a j ω))} := by
  let : NullSingletonClass (μ.map (a 0)):=by
    rw [(h.gauss 0).map_eq_gaussianReal,h.unitVar];exact nullSingletonClass_gaussianReal (by norm_num)
  have kp:=parityMass_pos
  filter_upwards [gaussian_edge_mass h] with m edge
  let r:ℝ:=(parityMass/16)/((2*m:ℕ)+1)
  have hr:0<r:=by dsimp [r];positivity
  exact (gaussian_five_pieces h L m hr (by positivity) edge).trans
    (weak_nonpositive_le_root_avoidance (2*m) h.indep h.meas)

#print axioms gaussian_avoidance_lower
end KiwiLean.R033
