import KiwiLean.R404.RingRimSpanningOwners
import KiwiLean.R404.RingPacketCountingIntegral
import KiwiLean.R404.RingSpanningCriticalTail
/-! # Summability of actual two-color packets on arbitrary rough rims
One whole observation window may contain arbitrarily many ordered packets.
Both colors use the same critical configuration. No a priori boundary exponent,
independence, smooth-boundary comparison or translational symmetry of the
window is required. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory Real Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open scoped BigOperators Classical
def twoColorPacket {V:Set Site} (D:Pointed V) (I:Set ℝ) (F:Set Site): Set Config:=
  let A:=roomPortCross V (rimPort D I) F
  A∩(flipColors ⁻¹' A)
theorem twoColorPacket_measurable {V:Set Site} (D:Pointed V) (fin:V.Finite) (I:Set ℝ) (F:Set Site):
    MeasurableSet (twoColorPacket D I F):=by
  have one:MeasurableSet (roomPortCross V (rimPort D I) F):=(roomPortCross_reads ..).measurableSet fin
  exact one.inter (one.preimage measurable_flipColors)
theorem actual_mixed_packet_price {ι:Type*} [LinearOrder ι] [Fintype ι] {V:Set Site} (D:Pointed V)
    (fin:V.Finite) (E F:Set Site) (I:ι→Set ℝ) (fit:∀i,I i⊆Icc 0 (2*π))
    (sorted:∀i j,i<j→∀a∈I i,∀b∈I j,a≤b) (inside:∀i,rimPort D (I i)⊆E)
    (quarter:(siteLaw critical).real (roomPortCross V E F)≤1/4) :
    ∑i,(siteLaw critical).real (twoColorPacket D (I i) F)≤4:=by
  let X:=fun ω=> (spanningPieces V E F (openSites ω) fin).card
  let Y:=fun ω=>X (flipColors ω)
  refine RingTransfer.packet_sum_le_four (siteLaw critical) _ (fun i=>twoColorPacket_measurable D fin _ F)
    X Y fin.toFinset.card (fun _=>spanningPieces_card_cap ..) (fun _=>spanningPieces_card_cap ..)
    (fun k=>(spanning_two_critical_tails fin quarter k).1) (fun k=>(spanning_two_critical_tails fin quarter k).2) ?_
  intro ω
  have dis:Disjoint (openSites ω) (openSites (flipColors ω)):=by
    apply disjoint_left.mpr
    intro x h yes
    change ω x=true at h
    change !(ω x)=true at yes
    simp [h] at yes
  apply true_two_color_packet_count D fin E F _ _ dis I fit sorted inside _
  · intro j yes
    exact (show ω∈twoColorPacket D (I j) F from (Finset.mem_filter.mp yes).2).1
  intro j yes
  exact (show ω∈twoColorPacket D (I j) F from (Finset.mem_filter.mp yes).2).2
#print axioms actual_mixed_packet_price
end KiwiLean.R398.Arm.Transform.Stop.Peel
