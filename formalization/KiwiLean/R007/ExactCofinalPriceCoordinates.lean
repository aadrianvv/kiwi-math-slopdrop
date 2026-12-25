import KiwiLean.R007.ExactSixMarkCofinalTargets
import KiwiLean.R007.ExactTrueFullGrid
import KiwiLean.R007.ExactMovingMeshCover
/-! Genuine scalar prices for a complete late pair and for one tightened mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
def completeLatePrice {L w v:ℕ}(n:ℕ)(lp:0<L)(x y:ArrayPair L):ℝ:=
  let q:=originalTilt n
  (originalScale n)^2*((tailPairLaw q L w).prod (tailPairLaw q L v)).real
     (late5Event n L (earlyFive lp x y))
def meshCash {size:ℕ→ℕ}(S:SharedIncoming (1/4) size)(G k:ℕ):ℝ:=
  let n:=size k;let M:=temperature n;let q:=originalTilt n
  let μ:=(tailPairLaw q (S.L k) (S.w k)).prod (tailPairLaw q (S.L k) (S.v k))
  let E:=(@lateFiber (S.L k) (S.w k) n (S.x k))×ˢ(@lateFiber (S.L k) (S.v k) n (S.y k))
  (originalScale n)^2*μ.real (E∩{z|twoTrueGrid M q (S.lp k) (S.x k) (S.y k) z.1 z.2
    (uniformKnot (1/4) SideCLT.b G) 1})

end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
