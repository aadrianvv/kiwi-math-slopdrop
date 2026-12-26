import KiwiLean.R398.PeelCoordinate

/-! A connected physical probe with a positive collar retains a positive
collar after projecting at a marked observer. This is invariant under
translating the physical board and its observer: only the actual physical
diameter enters. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

open Set Metric Filter KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
noncomputable section

theorem inverse_of_diameter {V : Set Site} (D : DiskMap V)
    {b d a : ℝ} (bp : 0<b) (dp : 0<d)
    (diam : ∀ x∈tileRegion V, ∀ y∈tileRegion V, dist x y≤b)
    {z : ℂ} (pre:z∈tileRegion V) (buffer:‖D.project z‖≤1-d) {w:ℂ}
    (near:dist w (D.project z)<min d (a*d/b)) :
    w∈ball (0:ℂ) 1 ∧ dist (D.map w) z<a := by
  let c := D.project z
  have sub : ball c d ⊆ ball (0:ℂ) 1 := by
    intro x h
    have le : dist c 0≤1-d := by rw [dist_zero_right];exact buffer
    exact mem_ball.mpr ((dist_triangle x c 0).trans_lt (by linarith only [le,mem_ball.mp h]))
  have inside := sub (mem_ball_self dp)
  have maps : MapsTo D.map (ball c d) (closedBall (D.map c) b) :=
    fun x hx => mem_closedBall.mpr (diam _ (D.into (sub hx)) _ (D.into inside))
  have wn : w∈ball c d := mem_ball.mpr (lt_min_iff.mp near).1
  have le := Complex.dist_le_div_mul_dist_of_mapsTo_ball (D.regular.1.mono sub) maps wn
  have same : D.map c=z := D.right (subset_closure pre)
  rw [same] at le
  refine ⟨sub wn,le.trans_lt ?_⟩
  have close := (lt_div_iff₀ bp).mp (lt_min_iff.mp near).2
  rw [div_mul_eq_mul_div,div_lt_iff₀ dp]
  simpa only [mul_comm b] using close

theorem collar_of_diameter {V : Set Site} (D : DiskMap V) {K H:Set ℂ}
    {b d a:ℝ} (bp:0<b) (dp:0<d) (diam:∀ x∈tileRegion V, ∀ y∈tileRegion V, dist x y≤b)
    (pre:K⊆tileRegion V) (buffer:∀ z∈K, ‖D.project z‖≤1-d)
    (clear:thickening a K ⊆ H) :
    thickening (min d (a*d/b)) (D.project '' K) ⊆ D.project '' H := by
  intro w near
  obtain ⟨_,⟨z,hz,rfl⟩,cl⟩ := mem_thickening_iff.mp near
  obtain ⟨bw,t⟩ := inverse_of_diameter D bp dp diam (pre hz) (buffer _ hz) cl
  exact ⟨_,clear (mem_thickening_iff.mpr ⟨z,hz,t⟩),D.left (ball_subset_closedBall bw)⟩

#print axioms inverse_of_diameter
#print axioms collar_of_diameter
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
