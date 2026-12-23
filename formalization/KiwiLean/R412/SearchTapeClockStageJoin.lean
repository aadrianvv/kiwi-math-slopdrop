import KiwiLean.R412.SearchTapeClockStageRead

/-! A true equality of the corresponding three-outcome partition step,
on the very same Boolean tape. An invalid numerical table is a permanent
reject, whereas an exhausted batch is a random retry. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 200000
namespace KiwiLean.R412.BitWork.LiveStep.Fields
open Bump Bump.Exact Shifts.Exact PrivateGrid
variable {X I:Type} [Fintype X] [DecidableEq X] {M t N m:ℕ}
  {L:LiveStep X I M t} {Q:Kit X I M N m} {hm:0<M} {s:TapeStage X M} {h:ℕ} {u:Kit.Deal X M t}
  (H:L.Fields Q hm s h u)
include H

theorem conclusion_read (col:List (Option (Cell X M)×SplitRows X M)) :
    mapGuard (fun a:TapeStage X M=>a.mean hm L.eq L.tag) (L.complete hm s h col).1=
      Q.conclude hm (s.mean hm L.eq L.tag) h (wireColours col s.tree.root L.item L.tag) u.2 := by
  let c:=wireColours col s.tree.root L.item L.tag;let S:=s.mean hm L.eq L.tag
  let page:=L.freshTable s h col;let d:=pageRead L.eq page.1
  let D:=Q.table S h c;let v:=metricWords L.xs d
  have E (x y:X) : (d x y).1.valid ∧ (d x y).1.read=D x y :=
    ⟨(H.metric_read col x y).1.1,(H.metric_read col x y).2⟩
  have valid:v.1=metricOK D:=metricWords_true L.xs H.all d D (fun x y=>(E x y).1) (fun x y=>(E x y).2)
  let a:=firstBatch hm L.xs s.tree.root L.eq L.tag L.small.1 L.fresh d
  have P:a.1.map (fun v=>v.decode s.tree.root hm L.eq L.tag)=takeFirst D (Q.u h) Q.vertices hm u.2 := by
    have V:=firstBatch_read hm L.xs s.tree.root H.all H.once L.eq L.tag H.eq H.tag L.small.1 L.fresh d u.2 H.small.1 H.fresh
      (fun x y=>(E x y).1)
    have F:(fun x y=>(d x y).1.read)=D:=funext fun x=>funext fun y=>(E x y).2
    exact V.trans (by rw [F,H.small.2,H.xs])
  by_cases ok:v.1=true
  · have Dv:metricOK D=true:=valid.symm.trans ok
    rw [Kit.conclude,ite_eq_left Dv,Kit.finish]
    change mapGuard _ (if v.1 then _ else _ : Guarded (TapeStage X M)×ℕ).1=_
    rw [ite_eq_left ok];change mapGuard _ (a.1.map _)=((takeFirst D (Q.u h) Q.vertices hm u.2).map _).map some
    rw [←P]
    cases z:a.1 with
    | none=>rfl
    | some row=>exact congrArg (fun x=>some (some x)) (H.old_to_new col row)
  have Dv:¬metricOK D=true:=fun E=>ok (valid.trans E)
  rw [Kit.conclude,ite_eq_right Dv]
  change mapGuard _ (if v.1 then _ else _ : Guarded (TapeStage X M)×ℕ).1=_
  rw [ite_eq_right ok];rfl

theorem execute_read :
    mapGuard (fun a:TapeStage X M=>a.mean hm L.eq L.tag) (L.execute hm s h).1=
      Q.guarded hm (s.mean hm L.eq L.tag) h u := by
  let S:=s.mean hm L.eq L.tag;let old:=pageRead L.eq s.costs
  let a:=allowLayer L.xs L.cells L.width L.small old L.profile L.path
  have T:a.1=Q.allow S h := by
    have v:=allowLayer_read Q S h (fun u=>H.xs ▸ H.all u) L.cells (L.cells_cover H.all)
      L.width L.small old L.profile L.path H.width H.small (fun u v=>⟨H.old u v,rfl⟩) H.profile H.path
    change (allowLayer L.xs L.cells L.width L.small old L.profile L.path).1=Q.allow S h
    rw [H.xs];exact v
  let p:=colourPages hm L.xs s.tree.root L.eq L.tag L.pages L.bySlot L.colours L.byMetric
  have P:p.1.map (fun c=>wireColours c s.tree.root L.item L.tag)=Q.colors hm S h u.1 := by
    have E (i x y) : (L.byMetric i x y).1.valid ∧ (L.byMetric i x y).1.read=(Q.atLevel S h).table i x y := by
      cases i with | none=>exact H.profile x y | some i=>exact H.path i x y
    have v:=colourPages_read (Q.atLevel S h) (Q.v h) (Kit.α M) hm L.xs s.tree.root H.all H.once
      L.eq L.tag L.item H.eq H.tag H.item L.pages (L.pages_cover H.all) L.bySlot H.bySlot L.colours
      L.byMetric u.1 H.colours E
    exact v.trans (by rw [H.xs];rfl)
  by_cases ok:a.1=true
  · have yes:Q.allow S h=true:=T.symm.trans ok
    rw [Kit.guarded,ite_eq_left yes,←P]
    unfold LiveStep.execute;change mapGuard _ (if a.1 then _ else _ : Guarded (TapeStage X M)×ℕ).1=_
    rw [ite_eq_left ok]
    change mapGuard _ (match p.1 with | none=>(none,a.2+p.2+4) | some col=>((L.complete hm s h col).1,a.2+p.2+(L.complete hm s h col).2+4)).1=_
    cases z:p.1 with
    | none=>rfl
    | some col=>exact H.conclusion_read col
  have bad:¬Q.allow S h=true:=fun e=>ok (T.trans e)
  rw [Kit.guarded,ite_eq_right bad]
  unfold LiveStep.execute;change mapGuard _ (if a.1 then _ else _ : Guarded (TapeStage X M)×ℕ).1=_;rw [ite_eq_right ok];rfl

#print axioms conclusion_read
#print axioms execute_read
end KiwiLean.R412.BitWork.LiveStep.Fields
