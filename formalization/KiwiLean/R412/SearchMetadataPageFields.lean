import KiwiLean.R412.SearchMetadataPageMeta
import KiwiLean.R412.SearchMetadataPayload
/-! Bind an actual metered width input and erase the dependent source
witnesses from the emitted record. The final package contains no input
graph `G`, truth oracle, or successful embedding. Its two underlying
finite key *types* only track static Lean indexing of stored names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
namespace PriceCase
variable (a:PriceCase h k) (scr:a.z.2.key.Script)
def payloadAtWidth (width:ℕ) (eq:width=a.d) : Option (a.Payload H scr)×ℕ :=
  let cap: a.w.GroundCaps a.q width:=eq.symm ▸ a.caps
  let cache:=a.w.groundCache a.q width cap
  let obs:=fetchTile H (⟨a.z.2.key,scr⟩:ShelfKey h) (Fintype.card (ShelfKey h)+width+3)
  match obs.1 with
  | none=>(none,obs.2+3)
  | some t=>
    let core:=snapshot a.rows a.o a.z a.w a.t a.base a.colour width cap t.place scr a.hits
    let hd:=readHeaders h a.z.2.key.level.val a.z.1.val cache.points.1 cache.labels.1
    let img:Snapshot a.z.2.key a.w.Label a.w.Column t.place scr a.n:=
      core.1.withHostCells t.forms t.sockets t.rules
    (some ⟨t,img,hd.1,by apply Snapshot.hostKeys;subst width;exact snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps t.place scr a.hits⟩,obs.2+(core.2+hd.2+6)+5)
theorem payloadAtWidth_eq (width:ℕ) (eq:width=a.d):
    a.payloadAtWidth H scr width eq=a.payloadFor H scr := by subst width;rfl
variable (host:(∃p,placementBook H a.z.2.key=some p) ∧ Nonempty a.z.2.key.Cells)
    (width:ℕ) (eq:width=a.d)
include host in
theorem payloadAtWidth_some : (a.payloadAtWidth H scr width eq).1.isSome := by
  obtain ⟨p,hp⟩:=host.1
  obtain ⟨v,hv,_,_,_⟩:=a.payloadFor_present H scr p hp
  rw [a.payloadAtWidth_eq H scr width eq,hv];rfl
def put : PageMeta H a.z scr×ℕ :=
  let q:=a.payloadAtWidth H scr width eq
  let v:=q.1.get (a.payloadAtWidth_some H scr host width eq)
  (⟨a.w.Label,a.w.Column,v.tile,v.img,v.head,v.keys,a.o⟩,q.2+width+4)
theorem put_fee : (a.put H scr host width eq).2≤a.payloadAllowance+a.d+4 := by
  change (a.payloadAtWidth H scr width eq).2+width+4≤_
  rw [a.payloadAtWidth_eq H scr width eq,eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (a.payloadFor_fee H scr) a.d) 4
theorem put_origin : (a.put H scr host width eq).1.origin=a.o:=rfl
/-- Whole dependent page equality. Downstream transports by ordinary
rewriting; no independent equalities of arbitrary equivalences are assumed. -/
def expectedPage (p:Placement H a.z.2.key) : PageMeta H a.z scr :=
  ⟨a.w.Label,a.w.Column,freezeTile H ⟨a.z.2.key,scr⟩ p,(a.currentImage p scr).1,a.preflightHead.1,
     snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits,a.o⟩
theorem put_page_eq (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p):
    (a.put H scr host width eq).1=a.expectedPage H scr p := by
  let t:=freezeTile H (⟨a.z.2.key,scr⟩:ShelfKey h) p
  let r:=a.withTile H scr t
  have B:(a.payloadAtWidth H scr width eq).1=some r.1:=by
    rw [a.payloadAtWidth_eq H scr width eq]
    simp only [payloadFor,fetchTile_at H (⟨a.z.2.key,scr⟩:ShelfKey h) p hp];rfl
  have J:(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr host width eq)=r.1:=by simp [B]
  dsimp only [put]
  rw [J]
  rfl
#print axioms put_page_eq
theorem put_reads (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p) :
    let v:=(a.put H scr host width eq).1
    v.I=a.w.Label ∧ v.C=a.w.Column ∧ v.tile=freezeTile H ⟨a.z.2.key,scr⟩ p ∧
      v.head=a.preflightHead.1 ∧ HEq v.img (a.currentImage p scr).1 := by
  obtain ⟨v,hv,vt,vh,vi⟩:=a.payloadFor_present H scr p hp
  have K:(a.payloadAtWidth H scr width eq).1=some v:=(congrArg Prod.fst (a.payloadAtWidth_eq H scr width eq)).trans hv
  have J:(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr host width eq)=v:=by simp [K]
  exact ⟨rfl,rfl,(congrArg Payload.tile J).trans vt,(congrArg Payload.head J).trans vh,J ▸ vi⟩
theorem put_clock_inputs (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p):
    let v:=(a.put H scr host width eq).1
    v.img.points.length=a.m ∧ v.head=a.preflightHead.1 := by
  let t:=freezeTile H (⟨a.z.2.key,scr⟩:ShelfKey h) p
  let r:=a.withTile H scr t
  have B:(a.payloadAtWidth H scr width eq).1=some r.1:=by
    rw [a.payloadAtWidth_eq H scr width eq]
    simp only [payloadFor,fetchTile_at H (⟨a.z.2.key,scr⟩:ShelfKey h) p hp];rfl
  have J:(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr host width eq)=r.1:=by simp [B]
  change ((a.payloadAtWidth H scr width eq).1.get _).img.points.length=_ ∧
    ((a.payloadAtWidth H scr width eq).1.get _).head=_
  rw [J];exact ⟨rfl,rfl⟩
#print axioms put_clock_inputs
theorem put_numeric [Nonempty a.z.2.key.Cells] (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p):
    let v:=(a.put H scr host width eq).1
    v.img.col.length=a.w.numCols ∧ v.head.bits=(a.w.toCode p scr a.o List.mem_finRange).bits := by
  let t:=freezeTile H (⟨a.z.2.key,scr⟩:ShelfKey h) p
  let r:=a.withTile H scr t
  have B:(a.payloadAtWidth H scr width eq).1=some r.1:=by
    rw [a.payloadAtWidth_eq H scr width eq]
    simp only [payloadFor,fetchTile_at H (⟨a.z.2.key,scr⟩:ShelfKey h) p hp];rfl
  have J:(a.payloadAtWidth H scr width eq).1.get (a.payloadAtWidth_some H scr host width eq)=r.1:=by simp [B]
  change ((a.payloadAtWidth H scr width eq).1.get _).img.col.length=_ ∧
    ((a.payloadAtWidth H scr width eq).1.get _).head.bits=_
  rw [J]
  have C:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  exact ⟨(congrArg List.length C.2.1).trans (a.w.metadataAlphabet_spec a.z.2.key.standardPrint List.mem_finRange).1,
    (a.preflightHead_actual p scr).2.2.2.2⟩
#print axioms put_numeric
theorem put_polynomial (h k:ℕ) : ∃j,∀(a:PriceCase h k) (scr:a.z.2.key.Script) (host) (w:ℕ) (eq:w=a.d),
    (a.put H scr host w eq).2≤(a.n+2)^j := by
  obtain ⟨j,J⟩:=((@payloadAllowance_growth h k).add (@growD h k)).add (VisitGrowth.const 4)
  exact ⟨j,fun a scr host w eq=>(a.put_fee H scr host w eq).trans (J a)⟩
#print axioms put_reads
#print axioms put_polynomial
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
