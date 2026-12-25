import KiwiLean.R404.RingPaintedArcTrim
import KiwiLean.R398.Dec23CriticalColorReversal
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead
theorem spin_flip_open (w:Config) : openSites (flipColors w)=(openSites w)ᶜ := by
  ext u
  change (!w u=true) ↔ ¬w u=true
  cases w u <;> decide
def dualTipBad {V:Set Site} (D:Pointed V) (z:Triple) (cut out:ℝ) : Set Config :=
  (⋃i:Fin 4, arm V (D.tipDist (ends4 0 (z 0) (z 1) (z 2) i)) cut out) ∪
  flipColors ⁻¹' (⋃i:Fin 4, arm V (D.tipDist (ends4 (z 0) (z 1) (z 2) (2*π) i)) cut out)
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

