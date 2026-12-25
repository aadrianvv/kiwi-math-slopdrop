import KiwiLean.R007.ExactCofinalPriceCoordinates
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
def movingMeshCash {size:ℕ→ℕ}(S:SharedIncoming (1/4) size)(G k:ℕ)(r:ℝ):ℝ:=
  let n:=size k;let M:=temperature n;let q:=originalTilt n
  let μ:=(tailPairLaw q (S.L k) (S.w k)).prod (tailPairLaw q (S.L k) (S.v k))
  let E:=(@lateFiber (S.L k) (S.w k) n (S.x k))×ˢ(@lateFiber (S.L k) (S.v k) n (S.y k))
  (originalScale n)^2*μ.real (E∩{z|twoTrueGrid M q (S.lp k) (S.x k) (S.y k) z.1 z.2
    (uniformKnot (1/4) SideCLT.b G) r})

end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming



