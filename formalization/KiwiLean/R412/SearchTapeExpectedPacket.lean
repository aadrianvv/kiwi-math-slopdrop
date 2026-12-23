import KiwiLean.R412.SearchTapeInputPacket
import KiwiLean.R412.SearchStaticSweepPage
import KiwiLean.R412.SearchStaticSweepCounts
import KiwiLean.R412.SearchMetadataExpectedPage
import KiwiLean.R412.SearchTapeCodeSheet
import KiwiLean.R412.SearchStaticClockExtraction
/-! Bind the *same* positive page to all its stored-dimensional fields;
the data itself is preserved under the known finite array sizes. The
geometric code occurs only in readback, never as an execution argument. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
theorem familyHeq {A:Type*} {x y:A} (T:A→Type*) (eq:x=y) (a:T x):HEq (cast (congrArg T eq) a) a:=by
  subst y;rfl
theorem receiveSame {X F:Type} (xs:List X) (es:List F) (word:Word)
    {R M N l w T t R' M' N' l' w' T' t':ℕ}
    (a:R=R') (b:M=M') (c:N=N') (d:l=l') (e:w=w') (f:T=T') (g:t=t'):
    HEq (receiveSheet xs es R M N l w T t word).1.1 (receiveSheet xs es R' M' N' l' w' T' t' word).1.1:=by
  subst R';subst M';subst N';subst l';subst w';subst T';subst t';rfl
namespace PageMeta
variable {z:SerialCell h (Fin n)} {s:z.2.key.Script} (p:PageMeta H z s)
attribute [local irreducible] receiveSheet readSupplyRegisters Snapshot.ordinals
omit [Fintype V] [Fintype E] in
theorem receiveActual {R M N l w T t:ℕ} (word:Word) (a:p.regs.outer=R) (b:p.regs.M=M)
    (c:p.img.degreeMax=N)(d:p.source.paint=l)(e:p.source.window=w)(f:p.regs.attempts=T)(g:p.regs.paintTries=t):
    HEq (p.receiveReal word).1 (receiveSheet p.img.points (p.img.ordinals p.keys).1.es.data R M N l w T t word).1.1:=by
  let dims:=fun r=>SupplySheet (z.2.key.Points (X:=Fin n)) z.2.key.Cells r p.regs.M p.img.degreeMax p.source.paint
    p.regs.attempts p.regs.paintTries
  let got:=(receiveSheet p.img.points (p.img.ordinals p.keys).1.es.data p.regs.outer p.regs.M p.img.degreeMax
    p.source.paint p.source.window p.regs.attempts p.regs.paintTries word).1.1
  change HEq (cast (congrArg dims p.outerRead) got) _
  have jump:HEq (cast (congrArg dims p.outerRead) got) got:=familyHeq dims p.outerRead got
  exact HEq.trans jump (receiveSame p.img.points (p.img.ordinals p.keys).1.es.data word a b c d e f g)
end PageMeta
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread
variable (a:PriceCase h k) (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "P" => a.expectedPage H s p
local notation "book" => (((P).img.ordinals (P).keys).1.es)
theorem expectedRegisters (valid:placementBook H a.z.2.key=some p):
    CoinReads C (readSupplyRegisters P).1:=by
  let host:HostPass H a.z.2.key:=⟨⟨p,valid⟩,inferInstance⟩
  apply clockSourceReads
  rw [←a.put_page_eq H s host a.d rfl p valid]
  exact (a.put_sweep_source s host a.d rfl p valid).trans (a.sweep_code p s)
theorem expectedPacket (valid:placementBook H a.z.2.key=some p) (word:Word):
    HEq ((P).receiveReal word).1 (codeSheet C (P).img.points (book).data word):=by
  have K:=a.expectedRegisters p s valid
  apply (P).receiveActual
  · exact K.rounds.trans (congrArg (outer (C).m) K.cut)
  · exact K.width
  · exact (snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p s a.hits).2.2
  · exact congrArg SweepSource.paint K.src
  · exact congrArg SweepSource.window K.src
  · exact K.inner
  exact K.paint
/-- Each physical bit vector is sent to its original random tape by the
explicit serialization of these two actual alphabet books. This object
is only used for law and pointwise correctness. -/
def expectedLottery:CoinField (C).words≃(C).Tape:=
  rollCode C (P).img.points (book).data (P).keys.points.2 (book).total
    (listing_size (P).img.points (P).keys.points.2 (P).keys.points.1) (listing_size (book).data (book).total (book).unique)
#print axioms expectedRegisters
#print axioms expectedPacket
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
