import KiwiLean.R398.KSHexBoundary
import KiwiLean.R398.KSHexObservable
import KiwiLean.R398.KSHexCorridorArm
import KiwiLean.R398.KSRelabel

open KiwiLean.R398.Arm.Transform.Stop.Peel.KS

#check @Hex.colorEvenEquiv
#check @Hex.colorOffsetEquiv_bits
#check @Hex.exposed_cycle
#check @Hex.plot_edge
#check @Hex.Anchors.contour
#check @Hex.Anchors.closedForm
#check @Hex.critical_loop_ncard
#check @Hex.interfaceHit_offset_white
#print axioms Hex.colorEvenEquiv
#print axioms Hex.exposed_cycle
#print axioms Star.through_or_constant
#print axioms Hex.Anchors.closedForm
#print axioms Hex.critical_loop_ncard
#print axioms Hex.interfaceHit_offset_white
#print axioms observable_switch_bound_permute
#print axioms Hex.twoHitProbability_le_laneArm
