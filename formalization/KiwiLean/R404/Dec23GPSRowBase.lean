import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace KiwiLean.R404.Triangular.GPSLocal
def rowBase (c d:ℝ) (i:ℕ):ℝ:=if i=0 then d else c
theorem rowBase_bounds {c d:ℝ} (one:1≤c) (cd:c≤d) (i:ℕ):1≤rowBase c d i ∧ rowBase c d i≤d:=by
  by_cases z:i=0
  · rw [rowBase,ite_eq_left z];exact ⟨one.trans cd,le_rfl⟩
  · rw [rowBase,ite_eq_right z];exact ⟨one,cd⟩

end KiwiLean.R404.Triangular.GPSLocal
