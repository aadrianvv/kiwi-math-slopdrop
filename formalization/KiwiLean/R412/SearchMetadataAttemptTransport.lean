import KiwiLean.R412.SearchTapePositiveRunner
import KiwiLean.R412.SearchTapePageReindex
/-! Change only certified dimensions, preserving all three-way statuses and the
literal sum of the signed sheet, LP/clock, and publishing costs. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
open BitWork ForestMeter Adaptive PrivateGrid
variable {h n:ℕ} {V E O:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {scr:z.2.key.Script} (p:PageMeta H z scr)
local notation "XX" => z.2.key.Points (X:=Fin n)
local notation "EE" => z.2.key.Cells
local notation "book" => ((p.img.ordinals p.keys).1.es)
attribute [local irreducible] tryPositive receiveReal Snapshot.ordinals pageAttempt readSupplyRegisters
omit [Fintype V] [Fintype E] in
theorem tryPositive_transport {m M N l T t b c:ℕ} {r:EE→ℕ}
    (raw:List RawLine) (word:Word) (send:p.PaperSubmit O)
    (cart:ClockCart XX p.I m) (dev:ReportDevice XX p.I EE z.2.key.RawRays N m r)
    (hm:0<p.regs.M) (pos:0<M) (sheet:SupplySheet XX EE (outer m c) M N l T t) (pub:Sender XX EE O M l)
    (mc:p.img.col.length=m) (Mw:p.regs.M=M) (Nc:p.img.degreeMax=N)
    (lc:p.source.paint=l) (tc:p.regs.attempts=T) (pc:p.regs.paintTries=t)
    (bc:p.source.bitHeader=b) (cc:p.regs.cut=c) (rc:p.img.rank=r)
    (hc:HEq (p.img.cellCart p.keys p.origin p.regs.M) cart)
    (hd:HEq (p.img.cellReport p.keys p.origin book) dev)
    (hs:HEq (p.receiveReal word).1 sheet) (hp:HEq (send (p.receiveReal word).1) pub):
    let q:=pageAttempt cart dev pos b c raw sheet pub
    p.tryPositive raw word send=(q.1,(readSupplyRegisters p).2+(p.img.ordinals p.keys).2+
      (p.receiveReal word).2+q.2+p.regs.M+8):=by
  intro q
  let sh:=p.receiveReal word
  let D:=p.img.cellReport p.keys p.origin book
  let a:=p.img.cellCart p.keys p.origin p.regs.M
  have K:=pageAttempt_reindex mc Mw Nc lc tc pc bc cc rc a cart D dev hm pos raw sh.1 sheet (send sh.1) pub hc hd hs hp
  have W:=p.tryPositive_run raw word send hm
  exact W.trans (congrArg (fun v:Guarded O×ℕ=>(v.1,(readSupplyRegisters p).2+(p.img.ordinals p.keys).2+sh.2+v.2+p.regs.M+8)) K)
#print axioms tryPositive_transport
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
