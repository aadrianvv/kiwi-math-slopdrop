import KiwiLean.R007.FixedSizeArrays
import KiwiLean.R007.GeometricArrays
import KiwiLean.R007.FiberMeasure
/-! Exact conditional sampling at any specified size and any Durfee side.
Both measures live on full pairs of wing-count arrays. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory YoungDiagram
open scoped ENNReal
def sizeFiber (n d:ℕ):Set (ArrayPair d) := {v | sizeOfArrays d v=n}
theorem sizeFiber_finite (n d:ℕ) : (sizeFiber n d).Finite := by
  exact Set.finite_coe_iff.mp (Finite.of_equiv (SidePartition n d) (sizedSideArrays n d))
theorem conditioned_wings (q:Tilt)(n d:ℕ):
    cond (pairLaw q d) (sizeFiber n d) = uniformOn (sizeFiber n d) := by
  let c:ℝ := (sideFactor q d)^2*(q:ℝ)^(n-d^2)
  have hc:0<c := mul_pos (pow_pos (sideFactor_pos q d) _) (pow_pos q.property.1 _)
  apply cond_constant_atoms _ _ (sizeFiber_finite n d) (ENNReal.ofReal c) (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top
  intro v hv
  change d^2+arrayMass v.1+arrayMass v.2=n at hv
  have E:arrayMass v.1+arrayMass v.2=n-d^2 := by omega
  calc pairLaw q d {v} = ENNReal.ofReal ((pairLaw q d).real {v}) := by simp
       _ = _ := by rw [pairLaw_atom,E]
#print axioms sizeFiber_finite
#print axioms conditioned_wings
end KiwiLean.R007