import KiwiLean.R412.SearchMetadataEmittedVerifier
import KiwiLean.R412.SearchMetadataSnapshotBudget
/-! Fixed-host polynomial setup and later geometry lookup charge for
the actual emitted row. Cardinality and width equalities come from the
measured page itself, not a purported successful schema. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
open scoped Classical
noncomputable section
def geometryBill (sh c x n k:ℕ) := (1+sh*(k+5)+4)+
    (fillBill c c c n k (planCellBill c c x c c k) (cutCellBill c c x k)
      (nodeBill c x k) (addressCap x k+3)+(3*c+1)+(3*c+1)+(3*c+1)+9)+6
theorem geometryBill_growth {A:Type} {s:A→ℕ} (sh c x n k:A→ℕ)
    (S:VisitGrowth s sh) (C:VisitGrowth s c) (X:VisitGrowth s x) (N:VisitGrowth s n) (K:VisitGrowth s k):
    VisitGrowth s (fun a=>geometryBill (sh a) (c a) (x a) (n a) (k a)):=by
  let ss:Growing s:=⟨sh,S⟩;let cc:Growing s:=⟨c,C⟩;let xx:Growing s:=⟨x,X⟩
  let nn:Growing s:=⟨n,N⟩;let kk:Growing s:=⟨k,K⟩
  let get (d:Growing s):=(3*d+2)*(kk+1)+kk+3
  let loc (d:Growing s):=1+d*(kk+4)+3
  let tip:=get cc+((3*cc+1)*(kk+1)+5)+loc xx+5
  let ed:=tip+tip+(get cc+((3*cc+1)*(kk+1)+4)+3)+(get cc+loc cc+get cc+5)+6
  let nd:=get cc+(loc xx+kk+4)+4
  let gp:=get cc+nd+nd+7
  let tab (d u:Growing s):=8*(d+1)^2*(kk+1)+((1+d*(u+4))+(4*d+1)*(kk+1)+4)+kk+5
  let cost:=tab cc ed+tab cc gp+tab cc nd+tab nn (loc xx+3)+8
  exact ((1+ss*(kk+5)+4)+(cost+(3*cc+1)+(3*cc+1)+(3*cc+1)+9)+6).bound
namespace PriceCase
variable {h k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (a:PriceCase h k)
  (scr:a.z.2.key.Script) (ok:(∃p,placementBook H a.z.2.key=some p)∧Nonempty a.z.2.key.Cells)
  (width:ℕ) (eq:width=a.d) (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p)
set_option quotPrecheck false
local notation "P" => (a.put H scr ok width eq).1
local notation "D" => ((P).img.ordinals (P).keys).1
theorem emittedGeometry_shape :
    (P).img.width=a.d ∧ (P).img.rulers.length=Fintype.card a.z.2.key.Cells ∧
    (P).img.sockets.closed.length=Fintype.card a.z.2.key.Cells ∧
    (D).es.data.length=Fintype.card a.z.2.key.Cells ∧ (D).xs.data.length=a.m := by
  let t:=freezeTile H (⟨a.z.2.key,scr⟩:ShelfKey h) p
  let r:=a.withTile H scr t
  have B:(a.payloadAtWidth H scr width eq).1=some r.1:=by
    rw [a.payloadAtWidth_eq H scr width eq]
    simp only [payloadFor,fetchTile_at H (⟨a.z.2.key,scr⟩:ShelfKey h) p hp];rfl
  have J:(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr ok width eq)=r.1:=by simp [B]
  let v:=(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr ok width eq)
  have E:(D).es.data.length=Fintype.card a.z.2.key.Cells:=(Fintype.card_fin _).symm.trans (Fintype.card_congr (D).es.equiv)
  have X:(D).xs.data.length=a.m:=(a.put_clock_inputs H scr ok width eq p hp).1
  change v.img.width=a.d ∧ v.img.rulers.length=_ ∧ v.img.sockets.closed.length=_ ∧ _
  rw [show v=r.1 from J]
  refine ⟨rfl,?_,?_,E,X⟩
  · change (a.z.2.key.ruleEnds).length=_
    simp only [Shape.ruleEnds,hostRows,List.length_map,Finset.length_toList,Finset.card_univ]
  · change p.socketDeck.closed.length=_
    simp only [Placement.socketDeck,hostRows,List.length_map,Finset.length_toList,Finset.card_univ]
def geometryAllowance (H:Diagram V E):=geometryBill (Fintype.card (Shape h)) (bookSize H h) a.m a.n a.d
theorem growGeometry (H:Diagram V E):Grow (fun a:PriceCase h k=>a.geometryAllowance H):=
  geometryBill_growth _ _ _ _ _ (VisitGrowth.const _) (VisitGrowth.const _) growM growN growD
theorem emittedGeometry_polynomial_fee : ((P).prepareGeometry D).2≤a.geometryAllowance H := by
  let c:=bookSize H h
  have G:=(P).prepareGeometry_setupFee D p hp
  have q:=verifier_lengths p hp
  have F:(verifierBooks p).cells.data.length=Fintype.card a.z.2.key.Cells:=fixedKeys_size _
  have K:Fintype.card a.z.2.key.Cells≤c:=F ▸ q.2.2.2.2.2
  obtain ⟨W,R,S,M,X⟩:=a.emittedGeometry_shape scr ok width eq p hp
  rw [W,R,S,M,X] at G
  refine G.trans ?_
  dsimp only [geometryAllowance,geometryBill,fillBill,tabBill,writeCost,planCellBill,tipCap,nodeBill,cutCellBill,getCap,addressCap]
  gcongr <;> first | exact q.2.2.2.1 | exact q.2.2.1 | exact K | exact q.2.2.2.2.2
#print axioms emittedGeometry_shape
#print axioms growGeometry
#print axioms emittedGeometry_polynomial_fee
end PriceCase
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
