import KiwiLean.R404.Dec23BiasMeshProbability
noncomputable section
open Set
namespace KiwiLean.R404.Triangular.RectPivotal
def betweenCritical (p : Set.Icc (0:ℝ) 1) : Set ℝ :=
  Ioo (min (p:ℝ) (1/2)) (max (p:ℝ) (1/2))

end KiwiLean.R404.Triangular.RectPivotal
