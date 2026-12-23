import KiwiLean.R412.SearchTapeFeeRegisterNames
import KiwiLean.R412.SearchTapePhysicalNamesBase
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchTapePriceRowWidth
import KiwiLean.R412.SearchTapeExpectedPacket
import KiwiLean.R412.SearchStaticCodeRows
import KiwiLean.R412.SearchStaticOriginalWords
import KiwiLean.R412.SearchStaticStoredQuality
/-! Dimension identities for physical per-page charge. Source length,
edge count, names, window width and output bits are not cost or success
premises: all equality follows from the static source and the actual
unstructured bit word. -/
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

theorem priceSizes:
    (cart).xs.length=a.m ∧ (dev).xs.length=a.m ∧ (P).img.points.length=a.m ∧
    (cart).names.length=a.p.labels.length ∧ (dev).es.length=(S).edges ∧
    (books).es.data.length=(S).edges :=by
  have x:(P).img.points.length=a.m:=(listing_size _ (P).keys.points.2 (P).keys.points.1).trans a.size_m.symm
  have e:(books).es.data.length=(S).edges:=listing_size _ (books).es.total (books).es.unique
  have l:=snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p s a.hits
    a.G a.graph a.conn a.two a.trees
  have ll:(cart).names=a.p.labels:=l.1.trans a.truePorts.labels.symm
  exact ⟨x,x,x,congrArg List.length ll,e,e⟩
theorem priceRegisters:
    (S).levels=(C).N ∧ (S).paint=(C).l ∧ (S).window=(C).w ∧ (S).bitHeader=(C).bits ∧
    a.sourceReg .M=M ∧ a.sourceReg .A=A ∧ a.sourceReg .R=outer (C).m A ∧
    a.sourceReg .T=(C).steps ∧ a.sourceReg .t=2*((C).l+4) ∧ a.yWidth=a.lpWidth a.charge.1.length :=by
  have eq:=a.sweep_code p s
  have levels:(S).levels=(C).N:=congrArg SweepSource.levels eq
  have paint:(S).paint=(C).l:=congrArg SweepSource.paint eq
  have window:(S).window=(C).w:=congrArg SweepSource.window eq
  have bits:(S).bitHeader=(C).bits:=congrArg SweepSource.bitHeader eq
  have reg (j:CoinReg):a.sourceReg j=coinValue (Fintype.card (C).X) (Fintype.card (C).E) (C).m (C).j (C).N (C).l (C).w j:=by
    unfold sourceReg;rw [eq,SweepSource.reg_val];rfl
  have cut:a.sourceReg .A=A:=reg .A
  refine ⟨levels,paint,window,bits,reg .M,cut,reg .R,reg .T,reg .t,?_⟩
  dsimp only [yWidth,lpWidth];rw [bits,cut]
theorem priceWordLengths (b:CoinField (C).words):
    let sh:=codeSheet C (P).img.points (books).es.data (List.ofFn b)
    sh.clock.length=a.clockCells ∧ sh.paint.length=a.paintCells ∧ sh.slot.length=a.slotCells:=by
  obtain ⟨_,_,v,_,_,e⟩:=a.priceSizes p s
  obtain ⟨lev,paint,_,_,mass,_,rounds,tries,count,_⟩:=a.priceRegisters p s
  have words:=codeSheet_lengths C (P).img.points (books).es.data (P).keys.points.2 (books).es.total
    (listing_size _ (P).keys.points.2 (P).keys.points.1) (listing_size _ (books).es.total (books).es.unique) b
  simpa only [clockCells,paintCells,slotCells,v,e,lev,paint,mass,rounds,tries,count] using words
theorem trueSignedLines:
    linesView a.charge.1=namedView (C).problem (C).order ∧
    ∀v∈a.charge.1,v.cells.length≤a.w.numCols ∧ v.Fits a.rowW :=by
  exact ⟨a.actual_words.trans (a.w.codeWords p s a.o List.mem_finRange).symm,
    fun v hv=>⟨(a.storedQuality.2 v hv).1.le,(a.storedQuality.2 v hv).2.1⟩⟩
#print axioms priceRegisters
#print axioms priceWordLengths
#print axioms trueSignedLines
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
