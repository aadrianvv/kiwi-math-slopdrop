import KiwiLean.R007.PinReadouts
/-! Recovery of the two whole endpoint states from central positions and
two exported raw flux coordinates. No differentiation of a path is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
abbrev SheetTrace := (ℚ ⊕ Bool) → ℝ

def fromPast (x p : ℝ) : State := ![x,x-2*p]
def fromFuture (x f : ℝ) : State := ![x,2*f-x]
def traceLeft (z : SheetTrace) : State := fromPast (z (.inl 0)) (z (.inr false))
def traceRight (q : ℚ) (z : SheetTrace) : State := fromFuture (z (.inl q)) (z (.inr true))
theorem fromPast_recovers (z : State) : fromPast (z 0) (leftRead z)=z := by
  funext i;fin_cases i <;> simp [fromPast,leftRead] <;> ring
theorem fromFuture_recovers (z : State) : fromFuture (z 0) (rightRead z)=z := by
  funext i;fin_cases i <;> simp [fromFuture,rightRead] <;> ring
theorem traceLeft_meas : Measurable traceLeft := by
  apply Measurable.of_eval;intro i;fin_cases i <;> simp [traceLeft,fromPast] <;> fun_prop
theorem traceRight_meas (q : ℚ) : Measurable (traceRight q) := by
  apply Measurable.of_eval;intro i;fin_cases i <;> simp [traceRight,fromFuture] <;> fun_prop


#print axioms fromPast_recovers
#print axioms fromFuture_recovers
end KiwiLean.R007.Gaussian
