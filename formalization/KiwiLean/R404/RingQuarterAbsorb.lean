import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
namespace KiwiLean.R404.RingTransfer
theorem quarter_gate_absorption (a b:ℝ) (pay:a≤b+(a*(1/4)+a*(1/4))):a≤2*b:=by linarith only [pay]
#print axioms quarter_gate_absorption
end KiwiLean.R404.RingTransfer
