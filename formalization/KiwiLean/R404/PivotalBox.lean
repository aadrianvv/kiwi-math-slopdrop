import KiwiLean.R404.PivotalCorePrice
import KiwiLean.R404.TriangularContourBoxes

/-! # The chart scale of a lattice square -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem box_metric (x : Site) : (latticeDist 0 x : ℝ) ≤ 2*euclideanRadius x := by
  simpa only [latticeDist,sub_zero] using latticeRadius_le_twice_euclidean x

theorem domain_box (R : ℕ) : Domain (boxAround 0 R) := by
  have zero : 0 ∈ boxAround 0 R := by simp [boxAround,latticeDist_self]
  refine ⟨finite_boxAround 0 R,zero,fun _ h => walk_boxAround zero h,?_⟩
  intro x hx r
  obtain ⟨n,hn⟩ := exists_nat_gt (2*r)
  obtain ⟨y,hy,path⟩ := LatticeCycle.exists_walk_outside_box hx n
  have large : (n:ℝ) < latticeDist 0 y := by
    exact_mod_cast not_le.mp (show ¬latticeDist 0 y ≤ n from hy)
  exact ⟨y,path,by linarith only [hn,large,box_metric y]⟩

theorem radius_box {R : ℕ} (big : 8 ≤ R) :
    (R:ℝ)/4 ≤ radius (boxAround 0 R) ∧ radius (boxAround 0 R) ≤ 3*(R:ℝ) := by
  have rp : (8:ℝ) ≤ R := by exact_mod_cast big
  apply crad_bounds (by linarith)
  · apply Subset.trans _ ((disk_inner ((R:ℝ)/2)).trans (tileRegion_mono ?_))
    · exact ball_subset_ball (by linarith)
    intro x hx
    change euclideanRadius x ≤ (R:ℝ)/2 at hx
    change latticeDist 0 x ≤ R
    exact_mod_cast (show (latticeDist 0 x:ℝ) ≤ R by linarith only [hx,box_metric x])
  apply Subset.trans _ ((disk_outer (2*(R:ℝ))).trans (closedBall_subset_closedBall (by linarith)))
  apply tileRegion_mono
  intro x hx
  have le : (latticeDist 0 x : ℝ) ≤ R := by exact_mod_cast (show latticeDist 0 x ≤ R from hx)
  change euclideanRadius x ≤ _
  linarith only [le,euclideanRadius_le_two_latticeDist_zero x]

theorem rim_exposed {R : ℕ} {x : Site} (e : latticeDist 0 x = R) :
    ∃ y, Exposed (boxAround 0 R) x y := by
  have exposed (y : Site) (out : R < latticeDist 0 y) (adj : adjacent x y) :
      ∃ y, Exposed (boxAround 0 R) x y := ⟨y,e.le,not_le.mpr out,adj⟩
  simp only [latticeDist,sub_zero,siteRadius] at e
  have cases : x.1 = R ∨ x.1 = -(R:ℤ) ∨ x.2 = R ∨ x.2 = -(R:ℤ) := by omega
  rcases cases with a|a|a|a
  · apply exposed (x.1+1,x.2) _ (by simp [adjacent])
    simp only [latticeDist,sub_zero,siteRadius];omega
  · apply exposed (x.1-1,x.2) _ (by simp [adjacent])
    simp only [latticeDist,sub_zero,siteRadius];omega
  · apply exposed (x.1,x.2+1) _ (by simp [adjacent])
    simp only [latticeDist,sub_zero,siteRadius];omega
  apply exposed (x.1,x.2-1) _ (by simp [adjacent])
  simp only [latticeDist,sub_zero,siteRadius];omega

#print axioms radius_box
#print axioms domain_box
#print axioms rim_exposed
end KiwiLean.R404.Triangular.PivotalAngle
