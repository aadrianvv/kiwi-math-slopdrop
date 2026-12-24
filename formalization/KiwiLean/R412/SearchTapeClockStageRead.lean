import KiwiLean.R412.SearchTapeClockStage
import KiwiLean.R412.SearchTapeFiniteRound

/-! Functional correctness of the complete paid transition for an
arbitrary reached state, not just a feasible point or winning row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact PrivateGrid
variable {X I:Type} [Fintype X] [DecidableEq X] {M t N m:ℕ}

structure LiveStep.Fields (L:LiveStep X I M t) (Q:Kit X I M N m) (hm:0<M) (s:TapeStage X M)
    (h:ℕ) (u:Kit.Deal X M t) : Prop where
  xs:L.xs=Q.vertices
  all:∀x,x∈L.xs
  once:L.xs.Nodup
  eq:∀x y,(L.eq x y).1=true ↔ x=y
  tag:∀a b,(L.tag a b).1=true ↔ a=b
  item:∀a b,(L.item a b).1=true ↔ a=b
  labels:∀i,i∈L.names ↔ i∈Q.labels.labels
  labelOnce:L.names.Nodup
  mass:∀i∈L.names,(L.mass i).1.valid ∧ (L.mass i).1.read=Q.labels.mass i
  support:∀i∈L.names,∀x,(L.support i x).1=true ↔ x∈Q.labels.points i
  blocked:∀x,(L.blocked x).1=true ↔ x∈Q.blocked h
  path:∀i x y,(L.path i x y).1.valid ∧ (L.path i x y).1.read=Q.path (s.tree.mean hm L.eq L.tag) h i x y
  old:∀x y,(pageRead L.eq s.costs x y).1.valid
  profile:∀x y,(L.profile x y).1.valid ∧ (L.profile x y).1.read=Q.profile h x y
  width:L.width.1.valid ∧ L.width.1.read=Q.v h
  small:L.small.1.valid ∧ L.small.1.read=Q.u h
  theta:L.theta.1.valid ∧ L.theta.1.read=Q.θ
  cap:L.cap.1.valid ∧ L.cap.1.read=Q.cap
  scale:L.scale.1.read=Q.s h
  bySlot:∀i,(L.bySlot i).1.valid ∧ (L.bySlot i).1.read=Layer.scale (Kit.α M) (Q.v h) i
  colours:∀a j i x,value (L.colours a j i x).1=(u.1 a j i x).val
  fresh:∀j i x,value (L.fresh j i x).1=(u.2 j i x).val

namespace LiveStep.Fields
variable {L:LiveStep X I M t} {Q:Kit X I M N m} {hm:0<M} {s:TapeStage X M} {h:ℕ} {u:Kit.Deal X M t}
  (H:L.Fields Q hm s h u) (col:List (Option (Cell X M)×SplitRows X M))
include H

theorem bump_read (i:Slot X (Cell X M) M) (x:X) :
    (L.bump s h col i x).1.valid ∧ (L.bump s h col i x).1.read=
      (Q.atLevel (s.mean hm L.eq L.tag) h).bump (wireColours col s.tree.root L.item L.tag)
        Q.labels s.tree.root Q.θ Q.cap (Q.s h) i x := by
  let p:=physicalPatch s L.eq L.tag L.item h col L.blocked L.path L.profile i
  let a:=Q.atLevel (s.mean hm L.eq L.tag) h
  let c:=wireColours col s.tree.root L.item L.tag
  let patch:=a.patch c i.1 i.2.1 i.2.2.1 i.2.2.2.1
  have B:p.Reads patch:=physicalPatch_reads Q hm s L.eq H.eq L.tag L.item h col L.blocked L.path L.profile
    H.blocked H.path H.profile H.old i
  have v:=p.valueWord_read patch B Q.labels L.mass L.support L.xs s.tree.root L.names L.theta.1 L.cap.1 L.scale.1
    H.theta.1 H.cap.1 i.2.2.2.2 x H.all H.labelOnce H.labels H.mass H.support
  exact ⟨v.1,v.2.trans (by rw [H.theta.2,H.cap.2,H.scale];rfl)⟩

theorem metric_read (x y:X) :
    let z:=pageRead L.eq (L.freshTable s h col).1 x y
    CertifiedTape z.1 ∧ z.1.read=Q.table (s.mean hm L.eq L.tag) h (wireColours col s.tree.root L.item L.tag) x y := by
  intro z
  let met:=layerWord L.xs L.cells (pageRead L.eq s.costs) L.profile (L.bump s h col)
  have V:=layerWord_read (Q.atLevel (s.mean hm L.eq L.tag) h) (wireColours col s.tree.root L.item L.tag)
    Q.labels s.tree.root Q.θ Q.cap (Q.s h) L.xs H.all L.cells (L.cells_cover H.all)
    (pageRead L.eq s.costs) L.profile (L.bump s h col) (fun u v=>⟨H.old u v,rfl⟩) H.profile (H.bump_read col) x y
  have E:z.1=(pack (met x y).1).1:=metricPage_lookup L.xs H.all L.eq H.eq met x y
  refine ⟨E ▸ certified_pack _,(congrArg Fraction.read E).trans ((pack_read _).trans ?_)⟩
  rw [Kit.table,square_eq (fun x=>H.xs ▸ H.all x)]
  exact V.2

theorem old_to_new (z:SplitRows X M) :
    (⟨s.tree.push h z,(L.freshTable s h col).1⟩:TapeStage X M).mean hm L.eq L.tag=
      (s.mean hm L.eq L.tag).save Q.vertices h (z.decode s.tree.root hm L.eq L.tag)
        (Q.table (s.mean hm L.eq L.tag) h (wireColours col s.tree.root L.item L.tag)) := by
  rw [Stage.save_eq _ (fun x=>H.xs ▸ H.all x)]
  exact congrArg₂ Stage.mk (s.tree.push_mean hm L.eq L.tag h z _) (funext fun x=>funext fun y=>(H.metric_read col x y).2)

#print axioms bump_read
#print axioms metric_read
#print axioms old_to_new
end LiveStep.Fields
end KiwiLean.R412.BitWork
