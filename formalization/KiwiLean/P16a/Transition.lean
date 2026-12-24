module
public import KiwiLean.P16a.TransitionUpper
public import KiwiLean.P16a.TransitionEquivalent
public import KiwiLean.P16a.Alteration

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

/-- The transition constant on the full open interval, including the
second branch where cancellation of overloaded sets is needed. -/
theorem transition_equivalent {t : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hc' : c < √2)
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c)) :
    (fun n => (f (π n+t n) n:ℝ)) ~[atTop] (fun n : ℕ =>
      let U := log ((n:ℝ)/t n)
      transitionConstant c * (U/log U)) :=
  transition_equivalent_of transition_upper alteration_branch hc hc' ht hu

end KiwiLean.P16a
