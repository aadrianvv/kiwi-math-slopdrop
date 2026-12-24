import KiwiLean.R412.SearchMetadataFaceCapTransfer
import KiwiLean.R412.SearchMetadataFaceToll
import KiwiLean.R412.SearchMetadataWireSizes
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
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
local notation "F" => a.publishedFace p scr
theorem faceFlagsFee (e:a.z.2.key.Cells) (i:a.w.Label) (x:a.z.2.key.Points (X:=Fin a.n)):
    ((S).edgeMember K e i x).2≤a.memberToll:=by
  have Z:=a.metadata_flag_sizes p scr
  have P:(S).labels.point.length=a.cache.labels.1.length*a.m:=Z.2.1
  have A:(S).guards.allowed.length=a.cache.edges.1.length*a.m:=Z.2.2.1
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
    have H:a.z.2.key.standardWords.edges.length≤shelfAxes h:=Finset.le_sup (f:=fun b:Shape h=>b.standardWords.edges.length) (Finset.mem_univ a.z.2.key)
    simpa only [Shape.standardWords,Finset.length_toList,Finset.card_univ] using H
  let dims:=a.pageDims p scr
  refine (S).faceAt_caps K a.o dims.1 dims.2.1 dims.2.2 y u k (by dsimp only [u];omega) C
    (fun e i=>(a.frozenMark_pay ⟨e,i⟩).trans S1) ?_ (scalar _ B.2.2.2.2.2.1) (scalar _ B.1)
    (fun e i x=>(a.faceFlagsFee p scr e i x).trans J) ?_ (scalar _ B.2.2.1) (scalar _ B.2.1)
    (fun i=>(Q i).trans (show w≤u by dsimp only [u];omega))
  · intro e;apply (a.z.2.key.endpoint_fee a.o a.d false e).trans
    apply le_trans _ O;unfold rootToll;gcongr
  · intro j;have H:=(a.all_scalars_fit p scr j.val).2.2.2.2.2.2.2
    exact ⟨(Nat.le_add_right ..).trans (H.trans WC),(Nat.le_add_left ..).trans (H.trans G)⟩
#print axioms growFaceToll
#print axioms faceFlagsFee
#print axioms publishedFace_charges
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
