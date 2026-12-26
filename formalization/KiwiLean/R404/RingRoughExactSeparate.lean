import KiwiLean.R404.RingRoughExactClip

/-! Two disjoint integer rectangles have a full lattice layer of
separation at unit scale. Multiplying all coordinates by n gives a
gap of at least n in the lattice metric. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
variable {P Q : Rect} {m : ℕ}

theorem stretch_gap (off : Disjoint P.sites Q.sites) (mp : 0 < m)
    {x y : Site} (hx : x ∈ (stretch P m).sites) (hy : y ∈ (stretch Q m).sites) :
    m ≤ latticeDist x y := by
  obtain ⟨px,py⟩ := active_of_site mp hx
  obtain ⟨qx,qy⟩ := active_of_site mp hy
  have axis : P.xhi < Q.xlo ∨ Q.xhi < P.xlo ∨ P.yhi < Q.ylo ∨ Q.yhi < P.ylo := by
    by_contra! h
    have hp : (max P.xlo Q.xlo,max P.ylo Q.ylo) ∈ P.sites :=
      ⟨le_max_left ..,max_le px h.1,le_max_left ..,max_le py h.2.2.1⟩
    exact disjoint_left.mp off hp ⟨le_max_right ..,max_le h.2.1 qx,le_max_right ..,max_le h.2.2.2 qy⟩
  have step {u v : ℤ} (h : u < v) : u*m + m ≤ v*m := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg m)
  simp only [stretch,Rect.sites,Set.mem_ofPred_eq] at hx hy
  simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]
  rcases axis with lt|lt|lt|lt <;> have := step lt <;> omega

theorem stretch_apart (off : Disjoint P.sites Q.sites) (mp : 0 < m) :
    Disjoint (stretch P m).sites (stretch Q m).sites := by
  apply disjoint_left.mpr
  intro x hx hy
  have low := stretch_gap off mp hx hy
  rw [latticeDist_self] at low
  omega

theorem stretch_remote (off : Disjoint P.sites Q.sites) :
    Remote (stretch P) (stretch Q) := by
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np x hx y hy
  have h : (n:ℝ) ≤ latticeDist x y := by exact_mod_cast stretch_gap off np hx hy
  have l : (1:ℝ) ≤ n := by exact_mod_cast np
  unfold meshRadius
  linarith

#print axioms stretch_remote
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
