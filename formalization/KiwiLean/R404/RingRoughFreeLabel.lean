import KiwiLean.R404.RingRoughFreePanel

/-! Use distinct positive residues for the members of a
finite panel, on one common mesh. The critical perturbation estimate
holds simultaneously, regardless of the intersections of the domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query
variable {ι : Type} [Fintype ι]

theorem generic (F : ι → Query) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ G : ι → Query, Free G ∧
      ∀ᶠ n in atTop, ∀ i, mass (errors ((F i).vote (K*n)) ((G i).vote n)) ≤ ε := by
  let N := Fintype.card (ι × Bool)
  let t := Fintype.equivFin (ι × Bool)
  let j := fun z => (t z).val+1
  have pos (z) : 0 < j z := Nat.succ_pos _
  have bound (z) : j z ≤ N := (t z).isLt
  have inj : Function.Injective j :=
    fun _ _ e => t.injective (Fin.ext (Nat.succ.inj e))
  have pay := eventually_all.mpr fun i => (F i).geometry.perturb (F i).color
    (pos (i,true)) (pos (i,false)) ep
  filter_upwards [pay,eventually_gt_atTop (4*N)] with K ok big
  have small (z w) : 2*(j z+j w) < K := by have := bound z;have := bound w;omega
  let G := fun i => (F i).adjust (small (i,true) (i,false)) (pos (i,true)) (pos (i,false))
  have tag (i : ι) (c) : ∀ x ∈ levels ((G i).terminal c), TaggedLevel K (j (i,c)) x := by
    cases c <;> exact move_levels _ _ _ _
  refine ⟨G,⟨?_,?_,?_⟩,eventually_all.mpr ok⟩
  · intro i c
    have h := (F i).geometry
    cases c
    · exact move_inside h.dst h.last h.size (by have := bound (i,false);omega) (pos (i,false))
    exact move_inside h.src h.first h.size (by have := bound (i,true);omega) (pos (i,true))
  · intro i c k
    apply disjoint_left.mpr
    intro x hx hy
    have e := (tag i c x hx).unique (wall_levels (F k).D K x hy) (by have := bound (i,c);omega)
    exact (pos (i,c)).ne' e
  intro i c k d ne
  apply disjoint_left.mpr
  intro x hx hy
  exact ne (inj ((tag i c x hx).unique (tag k d x hy) (by have := small (i,c) (k,d);omega)))

#print axioms generic
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
