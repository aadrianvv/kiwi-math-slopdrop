import KiwiLean.R404.RingRoughLatchChildren

/-! The fixed finite truth table is read from the rectangular list.
No independence between different child rectangles is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch)
variable {v : Quadrant} {m : ℕ} {B : ℝ} {G : ℕ → ℝ → Config}

theorem used_child (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    (frames : ∀ᶠ n in atTop, L.frame v B m n) (mp : 3 ≤ m) (clr : Clear R v m)
    (work : ∀ E ∈ L.tests v, Reads G E)
    (j : Slot (L.Label m)) (used : usedSlot (L.Active v m) Prod.fst j) :
    Reads G (L.child v m j) := by
  have pos : 0 < m := by omega
  by_cases far : Remote (L.source v m j) (L.sink v m j)
  · exact L.remote_child pos clr work j far
  rcases j with b|i|i|⟨i,j⟩
  · exact (far R.gap).elim
  · exact (L.old_gate frames pos clr (i:=i) used i.1 (d:=R.p)
      (by simp [stack,kit]) law).resolve_left far
  · have h := (L.old_gate frames pos clr (i:=i) used (!i.1) (d:=R.q)
      (by simp [stack,kit]) law).resolve_left (fun f => far f.symm)
    rw [R.query_reverse] at h
    exact h
  exact (far (L.opposite mp (i:=i) (j:=j) used.2.1 used.1)).elim

theorem row (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    (frames : ∀ᶠ n in atTop, L.frame v B m n) (mp : 3 ≤ m) (clr : Clear R v m)
    (work : ∀ E ∈ L.tests v, Reads G E) :
    ∀ j, eventCauchy uniform (fun n => {x | L.rowBits v m n (G n x) j = true}) := by
  obtain ⟨A,ok⟩ := L.stable clr
  have active : L.Active v m = A := by
    funext i; apply propext
    exact ⟨fun h => by obtain ⟨_,yes,eq⟩ := (h.and ok).exists;exact (eq i).mp yes,
      fun h => ok.mono fun _ eq => (eq i).mpr h⟩
  rw [← active] at ok
  let V := fun n (j : L.Label m) => boxAround (L.point v m n j) (railRadius m n)
  let W := fun n (x : ℝ) b => (elbowRect (drawn R.w n) (R.c n) v b).sites ∩
    openSites (sameColour R.b (G n x))
  apply cauchy_used_children uniform W (fun n => (R.p n).sites) (fun n => (R.q n).sites)
    V Prod.fst (L.enabled v m) (L.Active v m) ok
  intro j hj
  apply eventCauchy_congr _ (L.used_child law frames mp clr work j hj)
  refine Eventually.of_forall fun n => ?_
  have left : childLeft (R.p n).sites (V n) j = (L.source v m j n).sites := by
    rcases j with b|i|i|⟨i,k⟩ <;> simp only [childLeft,V,source,patch,Rect.box_sites]
  have right : childRight (R.q n).sites (V n) j = (L.sink v m j n).sites := by
    rcases j with b|i|i|⟨i,k⟩ <;> simp only [childRight,V,sink,patch,Rect.box_sites]
  ext x
  simp only [left,right,child,query,crossPiece,W,mem_preimage,mem_ofPred_eq,R.mask_sites]

theorem from_rectangles (charts : DomainCharts)
    (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    {t : Quadrant → Bool} (pat : elbowPattern t v)
    (work : ∀ E ∈ L.tests v, Reads G E) : Reads G (R.cross t) := by
  obtain ⟨B,_,good⟩ := L.frames v
  apply L.read charts law pat
  filter_upwards [good,clear R v,eventually_ge_atTop (3:ℕ)] with m frames clr mp
  exact L.row law frames mp clr work

#print axioms from_rectangles
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
