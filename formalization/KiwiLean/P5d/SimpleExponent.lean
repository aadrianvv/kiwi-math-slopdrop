import KiwiLean.P5d.SimpleSteps
import KiwiLean.P5d.ExponentRescaling

/-! The power law for independent, uniform signed-axis steps in
their original spatial units. -/
namespace KiwiLean.P5d.Simple
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {Y : Ω → ℕ → Direction d}

theorem simple_exponent (hd : 2 ≤ d) (hm : Measurable Y)
    (hi : iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω))
    (h : ∀ n, HasLaw (fun ω ↦ Y ω n) (directions d) (P : Measure Ω)) :
    Tendsto (fun n : ℕ ↦ log (expectedStrict P (steps Y) n) / log n) atTop
      (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
    Tendsto (fun n : ℕ ↦ log (expectedWeak P (steps Y) n) / log n) atTop
      (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (strictLis n (steps Y ω)) / log n) atTop
        (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      Tendsto (fun n : ℕ ↦ log (weakLis n (steps Y ω)) / log n) atTop
        (𝓝 (exponent (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact (iid hm hi h).isotropic_exponent hd (inv_pos.mpr hp) (covariance (Y := Y) (h 0))

#print axioms simple_exponent
end
end KiwiLean.P5d.Simple
