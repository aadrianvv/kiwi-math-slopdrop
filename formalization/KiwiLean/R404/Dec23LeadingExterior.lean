import KiwiLean.R404.Dec23LeadingWeighted
import KiwiLean.R404.Dec23NativePhysicalExterior
/-! The entire-plane measured probabilities, including both endpoint biases,
in the native leading-rank conventions. The two sides use the identical
atom and bias formulas; no rescaling of the profile is made here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
theorem leading_exterior_of_rectangle_and_first (rect:ReferenceRectangleInputs) (upper:UniformLocalUpper 1 1 1):
    LeadingExteriorPowers:=native_exterior_of_rectangle_and_first rect upper
#print axioms leading_exterior_of_rectangle_and_first
end KiwiLean.R404.Triangular.RecordCross
end
