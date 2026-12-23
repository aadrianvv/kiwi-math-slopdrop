import KiwiLean.S0002.PackedQSemantic
import KiwiLean.S0002.PackedFourierIdentityGrid

namespace KiwiLean.S0002.PackedQSemantic
open PhysicalFourier PackedPhysicalFourier

theorem chart_qStar_ge_one_sixth (p q : ℝ) : 1/6≤qStar (chartE p q) (chartG p q) (chartN p q) :=
  chart_qStar_ge_one_sixth_of_zero p q (PackedFourierIdentityGrid.difference_zero p q)

#print axioms chart_qStar_ge_one_sixth
end KiwiLean.S0002.PackedQSemantic
