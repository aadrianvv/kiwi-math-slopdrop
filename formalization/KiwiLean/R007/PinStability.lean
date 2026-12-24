import KiwiLean.R007.PinWindowSqueeze
import KiwiLean.R007.PinConcavity
import KiwiLean.R007.CoupledReference
import KiwiLean.P4a.WindowGrid
/-! Multiplicative boundary stability from two macroscopic anchors. The
constant is independent of the window duration and of its very small
unconditional survival probability: it only depends on the ratio between
two fixed, normalized walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

def pinWall (T t : ℝ) := exp (-t/2) + exp (-(T-t)/2)
def pinMass {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T d : ℝ) :=
  P.real {w | ∀ i : ℚ, J (interior T (grid T i)) w ≤ d*pinWall T (grid T i)}

theorem pinMass_mono {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T : ℝ) : Monotone (pinMass P J T) := by
  intro a b hab
  refine measureReal_mono ?_ (measure_ne_top P _)
  intro w h i
  exact (h i).trans (mul_le_mul_of_nonneg_right hab (add_nonneg (exp_pos _).le (exp_pos _).le))

theorem pinMass_pl {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (a b : ℝ) :
    pinMass P J T a ^ u * pinMass P J T b ^ v ≤ pinMass P J T (u*a+v*b) := by
  let k := fun i : ℚ => interior T (grid T i)
  have H := countable_gaussian_pl (eval_process law k) (fun i => eval_meas J (k i))
    (fun i => eval_mean law (k i)) hu hv hs
    (fun i => a*pinWall T (grid T i)) (fun i => b*pinWall T (grid T i))
  simpa only [pinMass,add_mul,mul_assoc,k] using H

#print axioms pinMass_pl
end KiwiLean.R007.Gaussian
