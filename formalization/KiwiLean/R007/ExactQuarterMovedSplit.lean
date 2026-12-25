import KiwiLean.R007.ExactQuarterAdjustableBracket
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
theorem quarter_fine_arbitrary_split {M γ r:ℝ}(rp:0<r)(big:32≤M)(gg:1/M≤γ)(G:ℕ)(gp:0<G)
    (fine:(SideCLT.b-1/4)/(G:ℝ)≤γ)(L w v n:ℕ)(lq:L=quarterSide M)
    (ld:M/2≤((L+w:ℕ):ℝ))(hd:((L+w:ℕ):ℝ)≤M)
    (le:M/2≤((L+v:ℕ):ℝ))(he:((L+v:ℕ):ℝ)≤M)
    (close:|((min (L+w) (L+v):ℕ):ℝ)/M-SideCLT.b|≤γ)
    (lp:0<L)(x y:ArrayPair L)
    (drift:3*γ*|sideOffset (boltzTilt M (by linarith)) L w v/sqrt M|≤3*r/4):
    let q:=boltzTilt M (by linarith);let μ:=(tailPairLaw q L w).prod (tailPairLaw q L v)
    let S:=(@lateFiber L w n x)×ˢ(@lateFiber L v n y)
    let cash:=fun r:ℝ=>(M*sqrt M)^2*μ.real (S∩{z|twoTrueGrid M q lp x y z.1 z.2 (uniformKnot (1/4) SideCLT.b G) r})
    let target:=(M*sqrt M)^2*μ.real (late5Event n L (earlyFive lp x y))
    cash r≤target+γ*fineQuarterError r ∧ target≤cash (-r)+γ*fineQuarterError r:=by
  subst L;exact quarter_fine_pair_bracket rp big gg G gp fine w v n ld hd le he close lp x y drift
#print axioms quarter_fine_arbitrary_split
end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming



