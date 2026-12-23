import KiwiLean.R412.SearchMetadataAttemptTransport
import KiwiLean.R412.SearchMetadataReplayAtCode
/-! Project the literal positive-program run, for arbitrary raw rows and bit pattern,
onto its very same original typed experiment. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "P" => a.expectedPage H s p
local notation "book" => (((P).img.ordinals (P).keys).1.es)
local notation "M" => 4096*(C).j
local notation "A" => namedCut C
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
  Fintype.card codeSheet Snapshot.ordinals PageMeta.receiveReal readSupplyRegisters
theorem try_expected_eq (placed:placementBook H a.z.2.key=some p) (bits word:Word) (raw:List RawLine):
    let q:=a.replayAtCode p s placed bits word raw
    (P).tryPositive raw word ((P).storedSubmit bits)=
      (q.1,(readSupplyRegisters P).2+((P).img.ordinals (P).keys).2+((P).receiveReal word).2+q.2+(P).regs.M+8):=by
  intro q
  let F:=a.expectedRegisters p s placed
  let Z:=a.pageDims p s
  let sh:=codeSheet C (P).img.points (book).data word
  let send:=a.senderForCode p s placed bits word
  let cart:=a.publishedCart p s M
  let dev:=a.publishedReport p s
  have hc:HEq ((P).img.cellCart (P).keys (P).origin (P).regs.M) cart :=
    HEq.trans (heq_of_eq (congrArg (fun j=>(P).img.cellCart (P).keys (P).origin j) F.width)) (a.publishedCart_public p s M).symm
  have hd:HEq ((P).img.cellReport (P).keys (P).origin book) dev:=(a.publishedReport_public p s).symm
  have hu:HEq ((P).receiveReal word).1 sh:=a.expectedPacket p s placed word
  have hs:HEq (((P).storedSubmit bits) ((P).receiveReal word).1) send:=
    senderAt_heq (((P).storedSubmit bits) ((P).receiveReal word).1) F.width (congrArg SweepSource.paint F.src)
  have receipt:=PageMeta.tryPositive_transport (O:=DiskFrame×Fraction)
    (m:=a.w.numCols) («M» := M) (N:=(C).N) (l:=(C).l) (T:=(C).steps) (t:=2*((C).l+4)) (b:=(C).bits)
    (c:= A) (r:=(C).n) P raw word ((P).storedSubmit bits) cart dev F.nonzero.2.1 (C).positive sh send
    Z.2.1 F.width Z.1 (congrArg SweepSource.paint F.src) F.inner F.paint (congrArg SweepSource.bitHeader F.src)
    F.cut Z.2.2 hc hd hu hs
  exact receipt
#print axioms try_expected_eq
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
