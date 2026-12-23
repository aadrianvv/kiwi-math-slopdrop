import KiwiLean.R412.SearchMetadataActualTests
import KiwiLean.R412.SearchMetadataHeaderBinding
/-! Full polynomial charge for writing the expanded product desk once.
The number of width tests may depend on the input; only the underlying
number of forms and the host-edge alphabet are fixed-host constants. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter Perturbation.Exact
def scriptShelf (h:ℕ):=Finset.univ.sup (fun b:Shape h=>b.scriptCap)
def testBill (c e q k:ℕ):=pairBookFee c q k+
  writeCost k c (cellCost k e e+4+2*k+5)+repeatBill (c*q) c k+k+6
theorem testBill_growth {A:Type} {s:A→ℕ} (c e q k:A→ℕ) (C:VisitGrowth s c) (E:VisitGrowth s e)
    (Q:VisitGrowth s q) (K:VisitGrowth s k):VisitGrowth s (fun a=>testBill (c a) (e a) (q a) (k a)):=by
  let cc:Growing s:=⟨c,C⟩;let ee:Growing s:=⟨e,E⟩;let qq:Growing s:=⟨q,Q⟩;let kk:Growing s:=⟨k,K⟩
  let x:=cc*qq;let cross:=1+cc*((4*qq+1)+2*qq+4)
  let pairs:=(8*(cc+1)^2)*(kk+1)+(8*(qq+1)^2)*(kk+1)+cross*(kk+1)+5
  let wr (n C:Growing s):=(1+n*(C+4))+(4*n+1)*(kk+1)+4
  let loc:=1+ee*(kk+4)+3;let cell:=wr ee (loc+kk+3)+loc+kk+7
  let idx:=(3*x+1)+8*(x+1)^2*(kk+1)+4
  let step:=((3*x+2)*(kk+1)+kk+3)+((3*cc+1)*(kk+1)+4)+kk+3
  exact (pairs+wr cc (cell+4+2*kk+5)+(idx+(1+x*(step+4))+5)+kk+6).bound
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k)
def expandedBudget:=testBill (scriptShelf h) (shelfAxes h) (a.preflightHead.1.l+1) a.d
theorem growExpandedBudget : Grow (fun a:PriceCase h k=>a.expandedBudget):=by
  have B:Grow (fun a:PriceCase h k=>a.preflightHead.1.l):=preflightHead_growth.mono (fun a=>by dsimp only;omega)
  exact testBill_growth _ _ _ _ (VisitGrowth.const _) (VisitGrowth.const _) (B.add (VisitGrowth.const 1)) growD
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
local notation "D" => ((S).ordinals K).1
theorem test_output_fee : ((S).testDesk D (a.preflightHead.1.l+1)).2≤a.expandedBudget:=by
  let b:=a.z.2.key;let q:=a.preflightHead.1.l+1
  have W:=(S).testDesk_pay D (show (S).panel=panelTable scr from rfl) q
  have P:b.scriptCap≤scriptShelf h:=Finset.le_sup (f:=fun a:Shape h=>a.scriptCap) (Finset.mem_univ _)
  have size:scr.1.val≤scriptShelf h:=(Nat.le_of_lt_succ scr.1.isLt).trans P
  have l:(D).es.data.length=b.standardWords.edges.length:=by
    rw [((S).ordinals_spec K).2.2.1,List.length_map]
    change (wholeList _ b.standardWords.edges).1.length=_
    rw [wholeList_val,List.length_map]
  have F:b.standardWords.edges.length≤shelfAxes h:=Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ _)
  have E:Fintype.card b.Cells≤shelfAxes h:=by simpa only [Shape.standardWords,Finset.length_toList,Finset.card_univ] using F
  have G:(D).es.data.length≤shelfAxes h:=l.le.trans F
  refine W.trans ?_
  change pairBookFee scr.1.val q a.d+writeCost a.d b.scriptCap (cellCost a.d (Fintype.card b.Cells) (D).es.data.length+4+2*a.d+5)+
    repeatBill (scr.1.val*q) scr.1.val a.d+a.d+6≤testBill (scriptShelf h) (shelfAxes h) q a.d
  dsimp only [testBill,pairBookFee,ForestMeter.crossCost,writeCost,cellCost,repeatBill,indexFee];gcongr
#print axioms growExpandedBudget
#print axioms test_output_fee
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
