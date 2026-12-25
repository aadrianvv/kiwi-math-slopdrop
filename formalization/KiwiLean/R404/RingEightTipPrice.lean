import KiwiLean.R404.RingArmFlipPrice
import KiwiLean.R404.RingTwoFourPrices
/-! # The finite union of the eight terminal faults is small under one fair law -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
theorem eight_tip_price {V:Set Site} (finite:V.Finite) (f h:Fin 4→Site→ℝ) {a b ep:ℝ}
    (eps:0<ep) (white:∀i,(siteLaw critical).real (arm V (f i) a b)<(ep/2)/8)
    (black:∀i,(siteLaw critical).real (arm V (h i) a b)<(ep/2)/8) :
    (siteLaw critical).real ((⋃i,arm V (f i) a b) ∪ flipColors ⁻¹' (⋃i,arm V (h i) a b))<ep := by
  apply two_four_prices _ _ _ _ eps white
  intro i
  rw [flip_arm_mass finite]
  exact black i
#print axioms eight_tip_price
end KiwiLean.R398.Arm.Transform.Stop.Peel
