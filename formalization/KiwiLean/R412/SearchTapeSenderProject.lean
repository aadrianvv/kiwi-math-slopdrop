import KiwiLean.R412.SearchMetadataPageDims
import KiwiLean.R412.SearchTapeOriginalSender
import KiwiLean.R412.SearchMetadataOriginalPage
import KiwiLean.R412.SearchTerminalSenderTransport
/-! An equality of the whole charged publisher, not just of the
semantic proposal. Its clock counts and slot data are reindexed only
by equalities of the actual header and saved all-coin packet. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
open BitWork ForestMeter Adaptive Perturbation PrivateGrid
variable {h n R M N l T t:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
set_option quotPrecheck false
local notation "X" => z.2.key.Points (X:=Fin n)
local notation "F" => z.2.key.Cells
def senderSheet (p:PageMeta H z s) (head:l=p.head.l) (w:ℕ)
    (sh:SupplySheet X F R M N l T t) (bits:Word) (report:ReportStore X F) (rows:List (Fin (l+4)×SplitRows X M)):
    Guarded (DiskFrame×Fraction)×ℕ:=
  let b:=readSupplyRegisters p;let book:=p.img.ordinals p.keys;let d:=book.1
  let ex:=p.img.pointWire p.keys;let ee:=d.es.sameKey p.img.width;let k:=p.img.width
  let pv:=verifierAt H z.2.key k
  match pv.1 with
  | none=>(some none,b.2+book.2+pv.2+4)
  | some tile=>
    let a:=measuredFinish tile.desk d.xs d.es k p.img.rulers p.img.sockets p.origin
    let sb:=slotBook d.xs d.es p.head.l M k;let grid:=cloneWord b.1.2.gridAlphabet
    let draw:=fun j:sb.1.Id=>
      let addr:=sb.1.fetch k j
      let g:=sh.slotWord ex ee w (head.symm ▸ addr.1)
      (g.1,addr.2+g.2+3)
    let rs:=pageTerminal p d report ex ee a.1 (head ▸ rows) (.inl p.origin)
      ordinalTest (bothKeys ordinalTest ex) sb.1 draw grid bits
    (rs.1,b.2+book.2+pv.2+a.2+sb.2+grid.2+rs.2+12)
theorem senderSheet_identify (p p':PageMeta H z s) (pEq:p=p')
    (r:outer p.img.col.length p.regs.cut=R) (m:p.regs.M=M) (z':p.img.degreeMax=N)
    (level:p.source.paint=l)(T':p.regs.attempts=T)(t':p.regs.paintTries=t)
    (head:l=p'.head.l) (w:ℕ) (wEq:p.source.window=w)
    (a:p.PageSupply) (b:SupplySheet X F R M N l T t) (eq:HEq a b) (bits:Word)
    (rep:ReportStore X F) (rows:List (Fin (l+4)×SplitRows X M)):
    senderAt (p.storedSubmit bits a) m level rep rows=p'.senderSheet head w b bits rep rows:=by
  subst p';subst R;subst M;subst N;subst l;subst T;subst t;subst w
  rw [←eq_of_heq eq];rfl
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "OP" => a.originalPage p s
attribute [local irreducible] PageMeta.senderSheet PageMeta.storedSubmit PageMeta.receiveReal senderAt codeSheet readSupplyRegisters Snapshot.ordinals
theorem senderForCode_pair_eq (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (report:ReportStore (C).X (C).E) (rows:List (Fin ((C).l+4)×SplitRows (C).X M)):
    (a.senderForCode p s placed bits (List.ofFn b)) report rows=
      (OP).senderSheet (rfl:(C).l=(OP).head.l) (C).w (codeSheet C (OP).img.points ((OP).img.ordinals (OP).keys).1.es.data (List.ofFn b)) bits report rows:=by
  have K:=a.expectedRegisters p s placed
  have F:=a.pageDims p s
  let word:=List.ofFn b
  let sh:=codeSheet C (P).img.points (books).es.data word
  have packet:HEq ((P).receiveReal word).1 sh:=a.expectedPacket p s placed word
  have rounds:outer (P).img.col.length (P).regs.cut=outer (C).m A:=
    (P).outerRead.symm.trans (K.rounds.trans (congrArg (outer (C).m) K.cut))
  have Z:=PageMeta.senderSheet_identify (R:=outer (C).m A) («M» := M) (N:=(C).N) (l:=(C).l)
    (T:=(C).steps) (t:=2*((C).l+4)) P OP (a.expected_original p s)
    rounds K.width (F).1 (congrArg SweepSource.paint K.src) K.inner K.paint
    rfl (C).w (congrArg SweepSource.window K.src) ((P).receiveReal word).1 sh packet bits report rows
  exact Z
theorem senderForCode_fee_eq (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (report:ReportStore (C).X (C).E) (rows:List (Fin ((C).l+4)×SplitRows (C).X M)):
    ((a.senderForCode p s placed bits (List.ofFn b)) report rows).2=
      ((OP).senderSheet (rfl:(C).l=(OP).head.l) (C).w (codeSheet C (OP).img.points ((OP).img.ordinals (OP).keys).1.es.data (List.ofFn b)) bits report rows).2:=
  congrArg Prod.snd (a.senderForCode_pair_eq p s placed bits b report rows)
#print axioms senderForCode_pair_eq
#print axioms senderForCode_fee_eq
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
