import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import KiwiLean.R404.DriveFactor

/-! Fill the unused clock by an independent Gaussian of variance six
per unit of time. This gives an exact identity for the characteristic
function in terms of the compensated observable. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open ProbabilityTheory
local notation "crit" => siteLaw critical

def completed (X : Config → ℝ × ℝ) (S : ℝ) (p : Config × ℝ) :=
  (X p.1).1 + Real.sqrt (6*(S-(X p.1).2))*p.2

theorem completed_measurable {X : Config → ℝ × ℝ} (m : Measurable X) (S : ℝ) :
    Measurable (completed X S) := by
  unfold completed
  fun_prop

def law (X : Config → ℝ × ℝ) (m : Measurable X) (S : ℝ) : ProbabilityMeasure ℝ :=
  ⟨((crit).prod (gaussianReal 0 1)).map (completed X S),
   (Measure.isProbabilityMeasure_map_iff (completed_measurable m S).aemeasurable).mpr inferInstance⟩

theorem inner (t a c : ℝ) :
    (∫ x, Complex.exp (↑t * ↑(a+c*x)*Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (↑t * ↑a * Complex.I) * charFun (gaussianReal 0 1) (t*c) := by
  rw [charFun_apply_real,← integral_const_mul]
  congr 1
  ext x
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem split_gaussian {S e : ℝ} (h : e ≤ S) (t a : ℝ) :
    Complex.exp (↑t * ↑a * Complex.I) *
      charFun (gaussianReal 0 1) (t * Real.sqrt (6*(S-e))) =
        Complex.exp (-3*(t:ℂ)^2*S) * factor t a e := by
  have sq : (Real.sqrt (6*(S-e)):ℂ)^2 = 6*((S:ℂ)-e) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith : 0 ≤ 6*(S-e))]
    push_cast
    rfl
  rw [charFun_gaussianReal,factor,phase,← Complex.exp_add,← Complex.exp_add]
  push_cast
  rw [mul_pow,sq]
  ring_nf

theorem boost {X : Config → ℝ × ℝ} {S : ℝ} (m : Measurable X)
    (hi : ∀ ω, (X ω).2 ≤ S) (t : ℝ) :
    charFun ((law X m S) : Measure ℝ) t =
      Complex.exp (-3*(t:ℂ)^2*S) * ∫ ω, factor t (X ω).1 (X ω).2 ∂crit := by
  rw [charFun_apply_real]
  change (∫ x, Complex.exp (↑t * ↑x * Complex.I)
    ∂((crit).prod (gaussianReal 0 1)).map (completed X S)) = _
  have cm := completed_measurable m S
  rw [integral_map cm.aemeasurable (by fun_prop),integral_prod,← integral_const_mul]
  · congr 1
    ext ω
    exact (inner t (X ω).1 _).trans (split_gaussian (hi ω) t (X ω).1)
  apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
  exact Eventually.of_forall fun p => by simp [Complex.norm_exp]

#print axioms boost

end
end KiwiLean.R404.Triangular.Drive
