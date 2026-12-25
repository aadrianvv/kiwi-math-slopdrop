import KiwiLean.R007.OriginalSizePrice
import KiwiLean.R007.ExactIncomingTarget
import KiwiLean.R007.ExactFourWingMarkedLLT
import KiwiLean.R007.ExactPairLateBridgePrice

/-! The two smooth physical Fourier prices apply to the two actual
partition-size fibers with the observed low arrays, not surrogate
lattice bins. The signed incoming tilt is recomputed from each side's
own Durfee fluctuation and its own observed centered prefix area. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology Interval

theorem combinedArea_eq_tailWeight {w:ℕ}(L:ℕ)(v:ArrayPair w):
    combinedArea (L+1) v=tailWeight L v.1+tailWeight L v.2:=by
  have E (x:Fin w→ℕ):blockCharge (L+1) x=tailWeight L x:=by
    unfold blockCharge tailWeight
    apply sum_congr rfl;intro i _
    congr 1;omega
  exact congrArg₂ (·+·) (E _) (E _)

theorem true_late_fiber {L w n:ℕ}(x:ArrayPair L)(fit:baseArea w x≤n):
    lateFiber (w:=w) n x={z|combinedArea (L+1) z=n-baseArea w x}:=by
  ext v;rw [late_charge];change _ ↔ combinedArea (L+1) v=_
  rw [combinedArea_eq_tailWeight];change baseArea w x+_=n ↔ _
  omega

structure RankedIncoming (a:ℝ) where
  L:ℕ→ℕ
  w:ℕ→ℕ
  low:∀k,ArrayPair (L k)
  u:ℝ
  v:ℝ
  cut:Tendsto (fun k=>knot (SideCLT.temperature k) (L k) 0) atTop (𝓝 a)
  side:Tendsto (fun k=>SideCLT.loc (SideCLT.temperature k) (L k+w k)) atTop (𝓝 u)
  early:Tendsto (fun k=>earlyAreaMark (SideCLT.temperature k) (SideCLT.temperature_pos k) (L k) (low k)) atTop (𝓝 v)

namespace RankedIncoming
variable {a:ℝ}
def seq (x:RankedIncoming a)(ap:0<a)(ab:a<SideCLT.b):
    AreaMarkSequence SideCLT.temperature SideCLT.temperature_pos where
  a:=a
  b:=SideCLT.b
  ap:=ap
  ab:=ab
  L:=x.L
  w:=x.w
  n:=fun k=>k-baseArea (x.w k) (x.low k)
  ξ:=(4*SideCLT.b)*x.u+x.v
  left:=x.cut
  right:=by
    simpa only[knot,Nat.cast_add] using
      SideCLT.macroscopic_side_of_loc SideCLT.temperature SideCLT.temperature_pos SideCLT.temperature_large _ x.side
  target:=(physical_incoming_target ap ab x.L x.w x.low x.cut x.side x.early).2

theorem pin_eventually (x:RankedIncoming a)(ap:0<a)(ab:a<SideCLT.b):
    ∀ᶠ k in atTop,lateFiber (w:=x.w k) k (x.low k)=(x.seq ap ab).pin k:=by
  filter_upwards [(physical_incoming_target ap ab x.L x.w x.low x.cut x.side x.early).1] with k hk
  exact true_late_fiber (x.low k) hk

theorem genuine_two_original_sizes (ap:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    (f g h j:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(hc:Continuous h)(jc:Continuous j):
    let X:=x.seq ap ab;let Y:=y.seq ap ab
    Tendsto (fun k=>(SideCLT.originalScale k:ℂ)^2*
       ∫z in (lateFiber (w:=x.w k) k (x.low k))×ˢ(lateFiber (w:=y.w k) k (y.low k)),
         X.test f g k z.1*Y.test h j k z.2
       ∂((tailPairLaw (boltzTilt (SideCLT.temperature k) (SideCLT.temperature_pos k)) (x.L k) (x.w k)).prod
         (tailPairLaw (boltzTilt (SideCLT.temperature k) (SideCLT.temperature_pos k)) (y.L k) (y.w k))))
       atTop (𝓝 (X.limit f g * Y.limit h j)):=by
  intro X Y
  apply (X.four_wing_two_exact_areas Y SideCLT.temperature_large f g h j fc gc hc jc).congr'
  filter_upwards [x.pin_eventually ap ab,y.pin_eventually ap ab] with k kx ky
  rw [kx,ky];rfl

#print axioms genuine_two_original_sizes
end RankedIncoming
end KiwiLean.R007.BlockFourier.MacroBridge
