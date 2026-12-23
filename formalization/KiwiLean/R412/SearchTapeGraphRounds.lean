import KiwiLean.R412.SearchTapePhysicalDeck
import KiwiLean.R412.SearchTapeStoredSender
import KiwiLean.R412.SearchTerminalPagePublish
import KiwiLean.R412.SearchMetadataRegisterFinish
import KiwiLean.R412.SearchMetadataVerifierShelf
import KiwiLean.R412.SearchMetadataSlotBook
import KiwiLean.R412.SearchStaticCopyLines

/-! No external terminal continuation. The graph bits, actual parsed
shared grid, emitted page, and already retained paint/report supply
every argument to the terminal verifier and the frame archivist. The
fixed placement is looked up, never supplied on the graph input. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive Perturbation PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {scr:z.2.key.Script}
def physicalSubmit (bits:List Bool):SubmitAll H h n (DiskFrame×Fraction):=
  fun _ _ imageV=>imageV.storedSubmit bits

def graphRound (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected):
    let pages:=(bareCode H h n bits L len hn con).1
    WireState (Fin pages.length) DiskFrame→Word→
      WireState (Fin pages.length) DiskFrame×Guarded (DiskFrame×Fraction)×ℕ:=
  let pages:=(bareCode H h n bits L len hn con).1
  lap (deckWidth pages) (deckRun pages (physicalSubmit bits))
#print axioms PageMeta.paintRead
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
