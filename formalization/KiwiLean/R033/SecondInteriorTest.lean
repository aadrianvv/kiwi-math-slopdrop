import KiwiLean.R033.SecondPhysicalEvent
import KiwiLean.R033.PhysicalInteriorTest

/-! In the drift case only negative arguments require a stochastic
right-end test. Positive arguments extend all the way to one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

def secondNegativeInterior (F : FBM (1/2)) (n : ℕ) (J : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | ∀ rev : Bool, ∀ x : ℝ, exp (-1/(2*exp J)) ≤ x →
    x ≤ exp (-(exp J / terminalScale n)) →
    (kac (n+1) (orderedDegree F n rev z)).eval (-x) < 0}

def secondPositiveExterior (F : FBM (1/2)) (n : ℕ) (μ J : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | ∀ rev : Bool, ∀ x : ℝ, exp (-1/(2*exp J)) ≤ x → x ≤ 1 →
    (kac (n+1) (oldChart n (physicalDriftWord F n μ z) rev)).eval x < 0}

def secondInteriorTest (F : FBM (1/2)) (n : ℕ) (μ J : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | ∀ rev : Bool, ∀ x : ℝ, exp (-1/(2*exp J)) ≤ |x| → |x| ≤ 1 →
    (x < 0 → |x| ≤ exp (-(exp J / terminalScale n))) →
    (kac (n+1) (oldChart n (physicalDriftWord F n μ z) rev)).eval x < 0}

end KiwiLean.R033
