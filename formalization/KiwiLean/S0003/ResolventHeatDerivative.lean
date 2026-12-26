import KiwiLean.S0003.DiagonalHeatDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace KiwiLean.S0003
open ContinuousLinearMap Submodule Function
open scoped NNReal ENNReal RealInnerProductSpace InnerProduct
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The time derivative of the actual Hilbert heat operator induced by the
compact resolvent, not merely of a family of scalar tests. -/
def resolventHeatVelocity (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (t:ℝ) (ht:0<t) (x:H) : H :=
  let C := resolventCoordinates R hc hs
  C.symm (diagonalHeatVelocity shiftedHeatRate shiftedHeatRate_nonneg t ht (C x))

theorem resolventHeat_hasDerivAt (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (t:ℝ) (ht:0<t) (x:H) :
    HasDerivAt (fun s:ℝ=>resolventHeat R hc hs (Real.toNNReal s) x)
      (resolventHeatVelocity R hc hs t ht x) t := by
  let C := resolventCoordinates R hc hs
  let L := C.symm.toLinearIsometry.toContinuousLinearMap
  have H := diagonalHeat_hasDerivAt shiftedHeatRate shiftedHeatRate_nonneg (C x) ht
  exact L.hasFDerivAt.comp_hasDerivAt t H

theorem resolventHeatVelocity_norm (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (t:ℝ) (ht:0<t) (x:H) :
    ‖resolventHeatVelocity R hc hs t ht x‖≤(1/t)*‖x‖ := by
  unfold resolventHeatVelocity
  dsimp only
  rw [LinearIsometryEquiv.norm_map]
  exact (diagonalHeatVelocity_norm shiftedHeatRate _ t ht _).trans_eq
    (congrArg ((1/t)*·) (LinearIsometryEquiv.norm_map _ x))

#print axioms resolventHeat_hasDerivAt
#print axioms resolventHeatVelocity_norm
end
end KiwiLean.S0003
