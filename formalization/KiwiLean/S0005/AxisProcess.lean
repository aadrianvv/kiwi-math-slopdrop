import KiwiLean.S0005.AxisRaw
import KiwiLean.S0005.AxisSums
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Projective

/-! S0005. The Euclidean Brownian law and its scalar heat tests. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

variable {d : ℕ}

def scaledGaussian (d : ℕ) (s : ℝ) : Measure (Space d) :=
  (stdGaussian (Space d)).map (fun v => Real.sqrt s • v)

def value (e : Space d) (t : Test) (i : Mode) (z : Space d) : ℂ :=
  (t.eval (proj e z):ℂ) * val e i z

def drift (e : Space d) (i : Mode) (z : Space d) : ℂ :=
  lap d i (val e i z) (value e .axis i z) (value e .belt i z)

/-- The scalar heat equation for a lifted pure mode, and the
non-concentration of a Gaussian direction at the two poles. -/
structure Heat (e : Space d) : Prop where
  unit : ‖e‖ = 1
  nonzero : ∀ᵐ v ∂stdGaussian (Space d), v ≠ 0
  interior : ∀ᵐ v ∂stdGaussian (Space d), |proj e v| < 1
  equation : ∀ (i : Mode) (z : Space d) {s : ℝ}, 0 < s →
    (∫ v, val e i.up (z + Real.sqrt s • v) ∂stdGaussian (Space d)) - val e i.up z =
      ∫ t in Icc (0:ℝ) s, ∫ v, drift e i (z + Real.sqrt t • v) ∂stdGaussian (Space d)

variable {Ω : Type*}

def radius (W : ℝ → Ω → Space d) (t : ℝ) (ω : Ω) : ℝ := ‖W t ω‖^2
def direction (e : Space d) (W : ℝ → Ω → Space d) (t : ℝ) (ω : Ω) : ℝ := proj e (W t ω)
def stopped (W : ℝ → Ω → Space d) (s : ℝ) (ω : Ω) (r : ℝ) := W (max 0 (min s r)) ω

structure Brownian [MeasurableSpace Ω] (μ : Measure Ω) (W : ℝ → Ω → Space d) : Prop where
  measurable : Measurable (Function.uncurry W)
  continuous : ∀ᵐ ω ∂μ, ContinuousOn (fun s => W s ω) (Icc (0:ℝ) 1)
  start : ∀ᵐ ω ∂μ, W 0 ω = 0
  indep : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 →
    IndepFun (stopped W s) (W t - W s) μ
  increment : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 →
    HasLaw (W t - W s) (scaledGaussian d (t-s)) μ

#print axioms Heat
#print axioms Brownian
end KiwiLean.S0005.Axis.Polar
