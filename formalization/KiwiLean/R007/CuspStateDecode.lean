import KiwiLean.R007.PinIdentification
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

theorem causal_decoded {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {T : ℝ} (ht : 0≤T) {q : ℚ} (hq : grid T q=T) :
    ∀ᵐ w ∂P, let z : SheetTrace := fun i => J (causalFamily T i) w
             traceLeft z = state J hidden 0 w ∧ traceRight q z = state J hidden T w := by
  filter_upwards [lpin_ae J 0,rpin_ae J T] with w p f
  change fromPast (J ((hidden 0).load (grid T 0)) w) (J (leftPin 0) w)=_ ∧
    fromFuture (J ((hidden 0).load (grid T q)) w) (J (rightPin T) w)=_
  rw [grid_zero ht,hq,p,f]
  exact ⟨fromPast_recovers _,fromFuture_recovers _⟩
#print axioms causal_decoded
end KiwiLean.R007.Gaussian
