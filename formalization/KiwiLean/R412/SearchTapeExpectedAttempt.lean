import KiwiLean.R412.SearchTapeExpectedPacket
import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchTapePageReindex
/-! Remove every finite-dimension cast between the actual executable
positive page and its true row interpretation. Both run the same real
LP/clock, retained report, terminal sampling and binary frame publisher;
even their metered inner costs coincide. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "P" => a.expectedPage H s p
local notation "book" => ((P.img.ordinals P.keys).1.es)
local notation "M" => 4096*C.j
local notation "A" => cutBound C.N (Fintype.card C.X)
def senderForCode (placed:placementBook H a.z.2.key=some p) (bits word:Word):
    Sender C.X C.E (DiskFrame×Fraction) M C.l:=
  let F:=a.expectedRegisters p s placed
  senderAt ((P.storedSubmit bits) (P.receiveReal word).1) F.width (congrArg SweepSource.paint F.src)
def replayAtCode (placed:placementBook H a.z.2.key=some p) (bits word:Word) (raw:List RawLine):=
  pageAttempt (a.publishedCart p s M) (a.publishedReport p s) C.positive C.bits A raw
    (codeSheet C P.img.points book.data word) (a.senderForCode p s placed bits word)
theorem try_expected_eq (placed:placementBook H a.z.2.key=some p) (bits word:Word) (raw:List RawLine):
    let q:=a.replayAtCode p s placed bits word raw
    P.tryPositive raw word (P.storedSubmit bits)=
      (q.1,(readSupplyRegisters P).2+(P.img.ordinals P.keys).2+(P.receiveReal word).2+q.2+P.regs.M+8):=by
  intro q
  let F:=a.expectedRegisters p s placed
  let Z:=a.pageDims p s
  have C':HEq (P.img.cellCart P.keys P.origin P.regs.M) (a.publishedCart p s M):=by
    rw [show P.regs.M=M from F.width];exact (a.publishedCart_public p s M).symm
  have S:=a.expectedPacket p s placed word
  let sh:=P.receiveReal word
  have D:HEq (P.img.cellReport P.keys P.origin book) (a.publishedReport p s):=(a.publishedReport_public p s).symm
  have T:=pageAttempt_reindex Z.2.1 F.width Z.1 (congrArg SweepSource.paint F.src) F.inner F.paint
    (congrArg SweepSource.bitHeader F.src) F.cut Z.2.2 _ _ _ _ F.nonzero.2.1 C.positive raw _ _ _ _
    C' D S (senderAt_heq ((P.storedSubmit bits) sh.1) F.width (congrArg SweepSource.paint F.src))
  rw [P.tryPositive_run raw word (P.storedSubmit bits) F.nonzero.2.1]
  exact congrArg (fun z:Guarded (DiskFrame×Fraction)×ℕ=>
    (z.1,(readSupplyRegisters P).2+(P.img.ordinals P.keys).2+sh.2+z.2+P.regs.M+8)) T
#print axioms try_expected_eq
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
