module

public import KiwiLean.P16a.CriticalPrimes

/-! Prime weights localized around the average logarithmic size. -/

@[expose] public section
noncomputable section
namespace KiwiLean.P16a.Tilted
open Real

def penalty (L d : ℝ) (r : ℕ) : ℝ :=
  if L/r ≥ r*d/1000 then 0 else 4*log d

def weight (L d : ℝ) (r p : ℕ) : ℝ :=
  exp (d+10000 - penalty L d r - |log p-L/r|/(16*r)) / p

end KiwiLean.P16a.Tilted
