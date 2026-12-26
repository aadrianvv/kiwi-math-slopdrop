import KiwiLean.R404.RingRoughBarSeparate

/-! Resolve all terminal coincidences. Unlike a general
port perturbation, this operation moves each interior segment
rigidly and preserves the common length after rescaling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open Query
variable {ι : Type} [Fintype ι] {F : ι → Query} {R h : ℕ}

theorem LinkedAverages.approx (pay : LinkedAverages R) (a : ∀ i, Aligned R h (F i)) :
    Approx F := by
  apply approximate
  intro δ dp
  let N := Fintype.card (ι × Bool)
  let t := Fintype.equivFin (ι × Bool)
  let j := fun z => (t z).val+1
  have pos (z) : 0 < j z := Nat.succ_pos _
  have bound (z) : j z ≤ N := (t z).isLt
  have inj : Function.Injective j :=
    fun _ _ e => t.injective (Fin.ext (Nat.succ.inj e))
  have small := eventually_all.mpr fun i => (F i).geometry.perturb (F i).color
    (pos (i,true)) (pos (i,false)) dp
  obtain ⟨K,ok,big⟩ := (small.and (eventually_gt_atTop (4*N))).exists
  have cost (z w) : 2*(j z+j w) < K := by have := bound z;have := bound w;omega
  let G := fun i => (F i).adjust (cost (i,true) (i,false)) (pos (i,true)) (pos (i,false))
  have tag (i : ι) (c) : ∀ x ∈ levels ((G i).terminal c), TaggedLevel K (j (i,c)) x := by
    cases c <;> exact move_levels _ _ _ _
  refine ⟨K,G,by omega,?_,eventually_all.mpr ok⟩
  refine pay.free (F:=G) (h:=h*K) (fun i => (a i).adjust (cost (i,true) (i,false))
    (pos (i,true)) (pos (i,false))) ?_
  refine ⟨?_,?_,?_⟩
  · intro i c
    have g := (F i).geometry
    cases c
    · exact move_inside g.dst g.last g.size (by have := bound (i,false);omega) (pos (i,false))
    exact move_inside g.src g.first g.size (by have := bound (i,true);omega) (pos (i,true))
  · intro i c k
    apply disjoint_left.mpr
    intro x hx hy
    have e := (tag i c x hx).unique (wall_levels (F k).D K x hy) (by have := bound (i,c);omega)
    exact (pos (i,c)).ne' e
  intro i c k d ne
  apply disjoint_left.mpr
  intro x hx hy
  exact ne (inj ((tag i c x hx).unique (tag k d x hy) (by have := cost (i,c) (k,d);omega)))

#print axioms LinkedAverages.approx

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
