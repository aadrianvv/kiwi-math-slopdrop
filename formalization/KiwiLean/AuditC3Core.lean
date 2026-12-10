module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace KiwiLean.AuditC3

noncomputable def sharp : ℝ := 81215 / 144144

noncomputable def failProduct (es : List ℕ) (x : ℝ) : ℝ :=
  (es.map (fun e => 1 - x^e)).prod

/-- Expected group size contribution under split neighborhood comparisons. -/
noncomputable def groupValue (d l : ℕ) (es : List ℕ) : ℝ :=
  (l:ℝ)/2 + 1 - (∫ x in (0:ℝ)..1, (1-x)^l * failProduct es x) +
    (if l = 0 then ∫ x in (0:ℝ)..1, x^d * failProduct (es.map (· - 1)) x else 0)

end KiwiLean.AuditC3
