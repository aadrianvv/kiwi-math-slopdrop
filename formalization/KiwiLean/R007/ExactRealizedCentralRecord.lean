import KiwiLean.R007.ExactCofinalPriceCoordinates
import KiwiLean.R007.ExactArrivalDisplacement
import KiwiLean.R007.ExactQuarterSplitLimit
/-! Eight actual early coordinates of a pair of shapes at the
quarter cut, and a compact region for them. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
structure QuarterInput (n:ℕ) where
  w:ℕ
  v:ℕ
  lp:0<quarterSide (temperature n)
  x:ArrayPair (quarterSide (temperature n))
  y:ArrayPair (quarterSide (temperature n))
def QuarterInput.obs {n:ℕ}(X:QuarterInput n):Arrival:=
  let M:=temperature n;let p:=temperature_pos n;let L:=quarterSide M
  (loc M (L+X.w),loc M (L+X.v),normalizedLowTriple M p X.lp (X.x.1,X.y.1),
     normalizedLowTriple M p X.lp (X.y.2,X.x.2))
def QuarterInput.price {n:ℕ}(X:QuarterInput n):ℝ:=
  SharedIncoming.completeLatePrice (w:=X.w) (v:=X.v) n X.lp X.x X.y
def tripleBox (R:ℝ):Set (ℝ×ℝ×ℝ):=Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
def arrivalBox (R:ℝ):Set Arrival:=Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ (tripleBox R ×ˢ tripleBox R))
theorem arrival_box_compact (R:ℝ):IsCompact (arrivalBox R):=by
  have B:IsCompact (tripleBox R):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact isCompact_Icc.prod (isCompact_Icc.prod (B.prod B))

end KiwiLean.R007.BlockFourier.MacroBridge

