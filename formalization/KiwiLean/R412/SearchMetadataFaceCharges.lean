import KiwiLean.R412.SearchMetadataFaceBinding
import KiwiLean.R412.SearchTapeFaceInterface
/-! Genuine single-page primitive charges for every graph, every
accepted script, and every valid or invalid LP tape whose entry width
is bounded. A paid site lookup uses the literal stored degree. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k)
def keyedToll:=1+a.col.seq.1.length*(a.d+4)+3
def rootToll:=(3*shelfAxes h+1)*(a.d+1)+5
def memberToll:=((3*(a.cache.labels.1.length*a.m)+1)*(a.d+1)+3)+((3*(a.cache.edges.1.length*a.m)+1)*(a.d+1)+3)+3
def faceToll:=a.keyedToll+a.markBudget+a.rootToll+a.memberToll+a.scalarBudget+1
theorem growFaceToll : Grow (fun a:PriceCase h k=>a.faceToll) := by
  let d:=growthOf (@growD h k);let m:=growthOf (@growM h k)
  let c:=growthOf ((@growNames h k).1.mono (show ∀a:PriceCase h k,a.col.seq.1.length≤nameLoad a.col.seq from fun _=>Nat.le_add_right ..))
  let l:=growthOf ((@growGround h k).2.1.mono (show ∀a:PriceCase h k,a.cache.labels.1.length≤nameLoad a.cache.labels from fun _=>Nat.le_add_right ..))
  let e:=growthOf ((@growGround h k).2.2.1.mono (show ∀a:PriceCase h k,a.cache.edges.1.length≤nameLoad a.cache.edges from fun _=>Nat.le_add_right ..))
  let one:=Growing.constant (s:=srcSize h k) 1
  let col:=one+c*(d+4)+3;let r:=Growing.constant (s:=srcSize h k) (3*shelfAxes h+1)*(d+1)+5
  let f:=((3*(l*m)+1)*(d+1)+3)+((3*(e*m)+1)*(d+1)+3)+3
  exact (col+growthOf (@growsRails h k).2.2+r+f+growthOf (@growScalarBudget h k)+1).bound
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
local notation "F" => a.publishedFace p scr
theorem faceFlagsFee (e:a.z.2.key.Cells) (i:a.w.Label) (x:a.z.2.key.Points (X:=Fin a.n)):
    ((S).edgeMember K e i x).2≤a.memberToll:=by
  have P:(S).labels.point.length=a.cache.labels.1.length*a.m:=by
    change (pairFlagCells a.cache.labels.1 a.cache.points.1 _ a.d).1.length=_
    simp only [pairFlagCells,flagCells,wholeList_val,crossRecords_val,List.length_map,List.length_product]
  have A:(S).guards.allowed.length=a.cache.edges.1.length*a.m:=by
    change (pairFlagCells a.cache.edges.1 a.cache.points.1 _ a.d).1.length=_
    simp only [pairFlagCells,flagCells,wholeList_val,crossRecords_val,List.length_map,List.length_product]
  have B:=(S).edgeMember_work K e i x
  rw [P,A] at B;exact B
theorem publishedFace_charges (y:TapeRow a.w.numCols) (w:ℕ) (Q:∀i,(y.fetch i).1.width≤w):
    (F).RawCaps y (a.scalarBudget+w+1) a.faceToll := by
  let k:=a.faceToll;let u:=a.scalarBudget+w+1
  have WC:a.scalarBudget≤u:=by dsimp only [u];omega
  have C:a.keyedToll≤k:=by dsimp only [k,faceToll];omega
  have S1:a.markBudget≤k:=by dsimp only [k,faceToll];omega
  have O:a.rootToll≤k:=by dsimp only [k,faceToll];omega
  have J:a.memberToll≤k:=by dsimp only [k,faceToll];omega
  have G:a.scalarBudget≤k:=by dsimp only [k,faceToll];omega
  have B:=a.all_scalars_fit p scr 0
  have scalar (v:Fraction) (H:fitScalar v a.scalarBudget):
      (Snapshot.copyScalar v).1.width≤u ∧ (Snapshot.copyScalar v).2≤k:=⟨H.2.1.trans WC,H.2.2.trans G⟩
  have cap:Fintype.card a.z.2.key.Cells≤shelfAxes h:=by
    have H:=Finset.le_sup (f:=fun b:Shape h=>b.standardWords.edges.length) (Finset.mem_univ a.z.2.key)
    simpa only [Shape.standardWords,Finset.length_toList,Finset.card_univ] using H
  refine ⟨by omega,?_,?_,?_,fun _ _=>scalar _ B.2.2.2.2.2.1,fun _ _ _=>scalar _ B.1,?_,?_,
    scalar _ B.2.2.1,scalar _ B.2.1,fun i=>(Q i).trans (by dsimp [u];omega)⟩
  · intro j e q;change ((S).keyedColumn K _).2≤k;exact ((S).keyed_fee K _).trans C
  · intro j e i;exact (a.frozenMark_pay ⟨e,i⟩).trans S1
  · intro j e;apply (a.z.2.key.endpoint_fee a.o a.d false e).trans
    apply le_trans _ O;unfold rootToll;gcongr
  · intro e i _ x;exact (a.faceFlagsFee p scr e i x).trans J
  · intro j;have H:=(a.all_scalars_fit p scr j.val).2.2.2.2.2.2.2
    exact ⟨(Nat.le_add_right ..).trans (H.trans WC),(Nat.le_add_left ..).trans (H.trans G)⟩
#print axioms growFaceToll
#print axioms faceFlagsFee
#print axioms publishedFace_charges
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
