import KiwiLean.R404.RingRoughFreeSend

/-! Choose distinct offsets for the individual queries. This
removes all inter-query coincidences of domain walls, in addition to
the separation of the interior marks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query
variable {ι : Type} {F : ι → Query}

structure Distinct (F : ι → Query) : Prop extends Free F where
  walls : ∀ i j, i ≠ j → Disjoint (levels (F i).D) (levels (F j).D)

theorem Distinct.restrict {α : Type} {f : α → ι} (h : Distinct F) (inj : Function.Injective f) :
    Distinct (F ∘ f) :=
  ⟨h.toFree.restrict inj,fun _ _ e => h.walls _ _ (inj.ne e)⟩

theorem separate (h : Free F) {K : ℕ} (kp : 0 < K) {j : ι → ℕ}
    (small : ∀ i, 2*j i < K) (inj : Function.Injective j) :
    Distinct (fun i => (F i).relocate kp (j i)) := by
  have marks (i : ι) (c : Bool) : ((F i).relocate kp (j i)).terminal c =
      send K (j i) ((F i).terminal c) := by cases c <;> rfl
  have walls (i : ι) : ((F i).relocate kp (j i)).D = send K (j i) (F i).D := rfl
  have off (i k) (P Q : Rect) (e : i = k → Disjoint (levels P) (levels Q)) :
      Disjoint (levels (send K (j i) P)) (levels (send K (j k) Q)) := by
    rcases eq_or_ne i k with rfl|ne
    · rw [send_levels,send_levels]
      exact disjoint_image_of_injective (tilt_strict kp _).injective (e rfl)
    apply disjoint_left.mpr
    intro x a b
    exact ne (inj ((send_tag _ _ _ a).unique (send_tag _ _ _ b)
      (by have := small i;have := small k;omega)))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i c
    rw [marks,walls]
    exact send_mark (h.inside i c) kp _
  · intro i c k
    rw [marks,walls]
    exact off _ _ _ _ (fun _ => h.clear _ _ _)
  · intro i c k d ne
    rw [marks,marks]
    exact off _ _ _ _ (fun _ => h.apart _ _ _ _ ne)
  intro i k ne
  rw [walls,walls]
  exact off _ _ _ _ (fun e => (ne e).elim)

theorem free_approx [Fintype ι] (h : Free F) (ok : ∀ i, Steady (F i).vote)
    {ε : ℝ} (ep : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∃ G : ι → Query, Distinct G ∧
      ∀ᶠ n in atTop, ∀ i, mass (errors ((F i).vote (K*n)) ((G i).vote n)) ≤ ε := by
  let j := fun i => (Fintype.equivFin ι i).val
  have inj : Function.Injective j :=
    fun _ _ e => (Fintype.equivFin ι).injective (Fin.ext e)
  have pay := eventually_all.mpr fun i => (F i).slide (ok i) (j i) ep
  filter_upwards [pay,eventually_gt_atTop (2*Fintype.card ι)] with K step big
  have kp : 0 < K := by omega
  have sm (i) : 2*j i < K := by have l : j i < Fintype.card ι := (Fintype.equivFin ι i).isLt; omega
  exact ⟨_,separate h kp sm inj,eventually_all.mpr fun i => step i kp⟩

#print axioms free_approx
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
