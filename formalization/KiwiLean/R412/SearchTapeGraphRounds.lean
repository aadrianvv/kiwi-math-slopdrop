import KiwiLean.R412.SearchTapePhysicalDeck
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
open BitWork ForestMeter Adaptive Perturbation
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {scr:z.2.key.Script}
namespace PageMeta
variable (p:PageMeta H z scr)
theorem paintRead:p.source.paint=p.head.l:=congrArg SweepSource.paint (sourceScan_fields p)
def storedSubmit (bits:List Bool):p.PaperSubmit (DiskFrame×Fraction):=fun sh report rows=>
  let b:=readSupplyRegisters p
  let r:=b.1.2;let w:=b.1.1.window
  let books:=p.img.ordinals p.keys
  let d:=books.1
  let ex:=p.img.pointWire p.keys
  let ee:=d.es.sameKey p.img.width
  let k:=p.img.width
  let placed:=verifierAt H z.2.key k
  match placed.1 with
  | none=>(some none,b.2+books.2+placed.2+4)
  | some tile=>
    let a:=measuredFinish tile.desk d.xs d.es k p.img.rulers p.img.sockets p.origin
    let sb:=slotBook d.xs d.es p.head.l r.M k
    let grid:=cloneWord r.gridAlphabet
    let draw:=fun j:sb.1.Id=>
      let addr:=sb.1.fetch k j
      let g:=sh.slotWord ex ee w (p.paintRead.symm ▸ addr.1)
      (g.1,addr.2+g.2+3)
    let z:=pageTerminal p d report ex ee a.1 (p.paintRead ▸ rows) (.inl p.origin)
      ordinalTest (bothKeys ordinalTest ex) sb.1 draw grid bits
    (z.1,b.2+books.2+placed.2+a.2+sb.2+grid.2+z.2+12)
end PageMeta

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
