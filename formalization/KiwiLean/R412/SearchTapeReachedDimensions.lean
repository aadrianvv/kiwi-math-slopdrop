import KiwiLean.R412.SearchTapeFeeRegisterNames
import KiwiLean.R412.SearchTapeCodeRegisterFacts
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchTapePriceRowWidth
import KiwiLean.R412.SearchTapeExpectedPacket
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
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
private theorem arg5 (f:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ) {a b c d e A B C D E:ℕ}
    (ha:a=A) (hb:b=B) (hc:c=C) (hd:d=D) (he:e=E) : f a b c d e=f A B C D E := by
  subst A; subst B; subst C; subst D; subst E; rfl
private theorem arg4 (f:ℕ→ℕ→ℕ→ℕ→ℕ) {a b c d A B C D:ℕ}
    (ha:a=A) (hb:b=B) (hc:c=C) (hd:d=D) : f a b c d=f A B C D := by
  subst A; subst B; subst C; subst D; rfl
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
omit [Fintype V] [Fintype E] in
theorem priceRegisters:
    (S).levels=(C).N ∧ (S).paint=(C).l ∧ (S).window=(C).w ∧ (S).bitHeader=(C).bits ∧
    a.sourceReg .M=M ∧ a.sourceReg .A=A ∧ a.sourceReg .R=outer (C).m A ∧
    a.sourceReg .T=(C).steps ∧ a.sourceReg .t=2*((C).l+4) ∧ a.yWidth=a.lpWidth a.charge.1.length :=by
  obtain ⟨levels,paint,window,bits,mass,cut,rounds,tries,count⟩:=codeRegisterFacts C S (a.sweep_code p s)
  refine ⟨levels,paint,window,bits,mass,cut,rounds,tries,count,?_⟩
  exact congrArg₂ (fun b c=>solutionBits a.w.numCols a.charge.1.length b c+1) bits cut
theorem priceWordLengths (b:CoinField (C).words):
    let sh:=codeSheet C (P).img.points (books).es.data (List.ofFn b)
    sh.clock.length=a.clockCells ∧ sh.paint.length=a.paintCells ∧ sh.slot.length=a.slotCells:=by
  obtain ⟨_,_,v,_,_,e⟩:=a.priceSizes p s
  obtain ⟨lev,paint,_,_,mass,_,rounds,tries,count,_⟩:=a.priceRegisters p s
  have words:=codeSheet_lengths C (P).img.points (books).es.data (P).keys.points.2 (books).es.total
    (listing_size _ (P).keys.points.2 (P).keys.points.1) (listing_size _ (books).es.total (books).es.unique) b
  dsimp only
  refine ⟨words.1.trans ?_,words.2.1.trans ?_,words.2.2.trans ?_⟩
  · exact arg5 clockAddressCount v rounds.symm mass.symm lev.symm tries.symm
  · exact arg4 paintAddressCount v paint.symm mass.symm count.symm
  · exact arg4 slotAddressCount v e paint.symm mass.symm
#print axioms priceSizes
#print axioms priceRegisters
#print axioms priceWordLengths
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
