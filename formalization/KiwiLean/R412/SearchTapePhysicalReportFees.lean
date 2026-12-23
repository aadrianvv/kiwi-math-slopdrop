import KiwiLean.R412.SearchTapePhysicalReport
import KiwiLean.R412.SearchTapePhysicalCartRates
import KiwiLean.R412.SearchTapeReportCosts
import KiwiLean.R412.SearchTapeSurvivingOutput

/-! All reported prices and scores are charged on the very immutable
candidate producing the LP point. A physical output owns both its
newly packed distance table and its commercial signal bank. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter BoardMeter Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k)
def railBox:QueryCap:=⟨allAxesCap h a.n+2,axisRawFee h a.n a.d⟩
def scalarBox:QueryCap:=⟨a.scalarBudget,a.scalarBudget⟩
def rightCash:=axisCountFee h a.n a.d+axisSiteFee h a.n a.d+3
def addressCash:=a.equalityCash+(2*(1+shelfAxes h*(a.d+4)+3)+(2*shelfAxes h+2)+4)
def terminalDirs (M s:ℕ):=dirCap a.railBox a.scalarBox (a.probeBox M s) a.rightCash
def terminalJoint (N M s:ℕ) (old:QueryCap):=jointCap N a.d (Shape.boardShelf h) a.boardTableCash
  (a.terminalDirs M s) a.scalarBox old
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
local notation "P" => a.publishedReport p scr
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
variable [Nonempty a.z.2.key.Cells]
theorem report_real_fields (M s:ℕ) (v:TapeRow a.w.numCols) (ok:v.ok) (sz:Coeffs v s):
    (∀e x,a.railBox.Holds (P.raw e x)) ∧ (∀e,(P.right e).2≤a.rightCash) ∧
    a.scalarBox.Holds P.D ∧ a.scalarBox.Holds P.delta ∧ a.scalarBox.Holds P.face.bound ∧
    (∀j e x z,(a.probeBox M s).Holds (P.face.paidMetric P.rank M v j e x z)) ∧
    (∀e x j u,(a.probeBox M s).Holds (P.face.paidPart P.rank M v j e u x)) ∧
    (∀x z,(P.eq x z).2≤a.addressCash) ∧ (∀e f,(P.edge e f).2≤a.addressCash):=by
  let book:=(S.ordinals K).1.es
  have B (e:a.z.2.key.Cells) (x:X):=savedFees a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d e x
  have scalar (q:Fraction) (U:fitScalar q a.scalarBudget):a.scalarBox.Holds (Snapshot.copyScalar q):=
    ⟨U.1,U.2.1,U.2.2⟩
  have F:=a.all_scalars_fit p scr 0
  have size:book.data.length≤shelfAxes h:=by
    have d:=listing_size book.data book.total book.unique
    have C:=Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ a.z.2.key)
    rw [d];simpa only [Shape.standardWords,Finset.length_toList,Finset.card_univ] using C
  refine ⟨fun e x=>⟨(B e x).2.2.2.2.1,(B e x).2.2.2.2.2.1,(B e x).2.2.2.2.2.2.1⟩,?_,
    scalar _ F.2.2.2.1,scalar _ F.2.2.2.2.1,scalar _ F.2.2.1,
    fun j e x z=>(a.genuine_probe_bills p scr M s v ok sz j e false x z).2.2,
    fun e x j u=>(a.genuine_probe_bills p scr M s v ok sz j e u x x).2.1,?_,?_⟩
  · intro e;have Z:=B e (.inl a.o)
    exact Nat.add_le_add_right (Nat.add_le_add Z.2.2.2.1 (Z.2.2.2.2.2.2.2 _ le_rfl)) 3
  · intro x z;exact (S.pointWire_spec K x z).2.trans (Nat.le_add_right ..)
  · intro e f;apply (book.sameKey_spec S.width e f).2.trans
    unfold addressCash;apply le_trans _ (Nat.le_add_left ..);gcongr

theorem report_real_bank (M l s:ℕ) (v:TapeRow a.w.numCols) (ok:v.ok) (sz:Coeffs v s)
    (stage:TapeStage X M) (old:QueryCap) (O:∀x z,old.Holds (pageRead P.eq stage.costs x z)):
    let joint:=a.terminalJoint N M s old
    let B:=a.scalarBox;let R:=a.railBox;let part:=a.probeBox M s;let c:=a.addressCash;let g:=a.rightCash
    let q:=P.reportSheet M l v stage;let sc:=ReportPrice.score N M R B B part g
    let amp:=ReportPrice.amp B l M
    let lg:=ReportPrice.long B ⟨amp.width,2⟩ ⟨(ReportPrice.peakRead P.es.length c sc.width).width,2⟩ (ReportPrice.lip l M) P.xs.length
    q.2≤postBill P.xs.length P.es.length N M l joint R B B part B g c ∧
    (∀x z,(⟨joint.width+1,oldLookup P.xs.length c⟩:QueryCap).Holds (q.1.distance P.eq x z)) ∧
    ReportPrice.SignalCaps q.1.signal P.edge P.eq sc ⟨amp.width,2*amp.width+3⟩ ⟨lg.width,2*lg.width+3⟩
      (ReportPrice.bankScoreFee P.es.length P.xs.length c) (ReportPrice.bankLengthFee P.es.length c):=by
  intro joint B R part c g q sig amp lg
  obtain ⟨raw,right,D,delta,b,metric,side,eq,edge⟩:=a.report_real_fields p scr M s v ok sz
  have G:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have T:=a.publishedReport_fields p scr
  have po:=P.dir_caps M v R B part g raw D right metric
  have jt:=P.joint_caps M v stage (a.terminalDirs M s) B old (Shape.boardShelf h) a.boardTableCash G.2 b po O
  exact P.report_caps M l v stage joint R B B part B g c jt D delta b raw side right T.all T.eq eq edge
#print axioms report_real_fields
#print axioms report_real_bank
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
