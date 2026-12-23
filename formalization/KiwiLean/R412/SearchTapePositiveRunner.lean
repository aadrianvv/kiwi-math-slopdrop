import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapePageRunner
import KiwiLean.R412.SearchTapeInputPacket

/-! Enter one actual positive page using only its emitted data, the
unreduced matrix and a plain Boolean packet. Registers, vertex/edge books,
degree register, and all three random-field tapes are read before the
adaptive computation. The terminal continuation receives that very same
stored grid, not a resampled offset or a geometric oracle. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid
variable {h n:ℕ} {V E O:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {scr:z.2.key.Script}
namespace PageMeta
variable (p:PageMeta H z scr)
def tryPositive (raw:List RawLine) (word:Word) (send:p.PaperSubmit O):Guarded O×ℕ:=
  let b:=readSupplyRegisters p
  let r:=b.1.2
  if hm:0<r.M then
    let book:=p.img.ordinals p.keys
    let rep:=p.img.cellReport p.keys p.origin book.1.es
    let c:=p.img.cellCart p.keys p.origin r.M
    let sh:=p.receiveReal word
    let a:=pageAttempt c rep hm b.1.1.bitHeader r.cut raw sh.1 (send sh.1)
    (a.1,b.2+book.2+sh.2+a.2+r.M+8)
  else (some none,b.2+r.M+4)

omit [Fintype V] [Fintype E] in
theorem tryPositive_run (raw:List RawLine) (word:Word) (send:p.PaperSubmit O) (hm:0<p.regs.M):
    let book:=p.img.ordinals p.keys
    let sh:=p.receiveReal word
    let r:=pageAttempt (p.img.cellCart p.keys p.origin p.regs.M) (p.img.cellReport p.keys p.origin book.1.es)
      hm p.source.bitHeader p.regs.cut raw sh.1 (send sh.1)
    p.tryPositive raw word send=(r.1,(readSupplyRegisters p).2+book.2+sh.2+r.2+p.regs.M+8):=by
  simp only [tryPositive,dite_eq_left hm]
omit [Fintype V] [Fintype E] in
theorem tryPositive_reject (raw:List RawLine) (word:Word) (send:p.PaperSubmit O) (hm:¬0<p.regs.M):
    p.tryPositive raw word send=(some none,(readSupplyRegisters p).2+p.regs.M+4):=by
  simp only [tryPositive,dite_eq_right hm]
#print axioms outerRead
#print axioms receiveReal_fee
#print axioms tryPositive_run
end PageMeta
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
