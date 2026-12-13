module

public import KiwiLean.P16a.CriticalPrimes
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Regularity conditions on individual integers for the quantile bound. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real

/-- The integer x has few distinct small prime divisors. -/
def good (n x : ℕ) : Prop :=
  ((x.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ exp ((log (log n))^6))).card:ℝ) <
    log (log n)/100

end KiwiLean.P16a
