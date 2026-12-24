import KiwiLean.R007.ActualGaussian
import KiwiLean.P4a.WindowGrid
/-! An actual pin box in the two independent exterior noises squeezes the
finite-interval reference probability without ever evaluating a conditional
density on a single pin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
def whiteBox (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T a b : ℝ) : Set Ω :=
  {w | ∀ i : Bool, J (exterior T i) w ∈ Icc a b}
def freeGrid (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T : ℝ) : Set Ω :=
  {w | ∀ i : ℚ, J (load (grid T i)) w ≤ 0}
def boxWall (T t : ℝ) : ℝ := exp (-t/2) + exp (-(T-t)/2)
def finiteGrid (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T d : ℝ) : Set Ω :=
  {w | ∀ i : ℚ, J (interior T (grid T i)) w ≤ d*boxWall T (grid T i)}

theorem measurable_whiteBox (T a b : ℝ) : MeasurableSet (whiteBox J T a b) := by
  simp only [whiteBox,ofPred_forall]
  exact MeasurableSet.iInter fun i => (eval_meas J _) measurableSet_Icc

theorem measurable_finiteGrid (T d : ℝ) : MeasurableSet (finiteGrid J T d) := by
  simp only [finiteGrid,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (eval_meas J _) measurable_const
#print axioms measurable_whiteBox
#print axioms measurable_finiteGrid
end KiwiLean.R007.Gaussian
