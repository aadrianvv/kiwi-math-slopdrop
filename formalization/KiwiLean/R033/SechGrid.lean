import KiwiLean.R033.SechScalarSplit

/-! Regular mesh data for stationary persistence and its finite determinant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def sechGridPrice (G : PathLaw stationary) (N : ℕ) (h : ℝ) : ℝ :=
  G.μ.real {w | ∀ i : Fin N, G.X ((i.val : ℝ) * h) w ≤ 0}

def sechGridS (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  .of fun i j => if i < j then 1 else if j < i then -1 else 0

def sechAlpha (h : ℝ) (k : ℕ) : ℝ :=
  (2 / π) * arcsin ((cosh (((k : ℝ) * h) / 2))⁻¹)

def sechGridA (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  .of fun i j => sechGridS N i j * sechAlpha h (i.val - j.val + (j.val - i.val))

end KiwiLean.R033
