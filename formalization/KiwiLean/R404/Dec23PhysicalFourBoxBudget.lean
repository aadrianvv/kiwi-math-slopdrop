import KiwiLean.R404.Dec23SmallFourBudget
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23PhysicalStripRusso
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal
theorem strip_clip {p:Icc (0:ℝ) 1} {q:ℝ} {m:ℕ} (h:StripWindow p q m):
    StripWindow p (min q 1) m := ⟨lt_min h.pos zero_lt_one,fun n a b=>(min_le_left _ _).trans (h.lower n a b)⟩

#print axioms finite_radius_budget
end KiwiLean.R404.Triangular
