import KiwiLean.R404.TileSmallCut

/-! Each possible cluster value can be approached through
every sufficiently small circular crosscut. The input is the
connectedness of the tile-domain approach regions at that value. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site} {p g : ℂ → ℂ} {b x : ℂ}

structure Pair (V : Set Site) (p g : ℂ → ℂ) : Prop where
  dom : Domain V
  zero : p 0 = 0
  direct : DifferentiableOn ℂ p (tileRegion V)
  bij : BijOn p (tileRegion V) (ball 0 1)
  back : DifferentiableOn ℂ g (ball 0 1)
  left : LeftInvOn g p (tileRegion V)

theorem Pair.right (h : Pair V p g) : LeftInvOn p g (ball 0 1) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := h.bij.surjOn hz
  rw [h.left hw]

theorem Pair.into (h : Pair V p g) : MapsTo g (ball 0 1) (tileRegion V) :=
  h.left.mapsTo h.bij.surjOn

theorem Pair.cluster_hit (h : Pair V p g) (unit : ‖b‖ = 1)
    (cx : MapClusterPt x (𝓝[ball 0 1] b) g) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ z ∈ ball (0:ℂ) 1, dist z b = r ∧ dist (g z) x < ε := by
  obtain ⟨s,sp,se,near⟩ := centered_ball x ep
  let S := tileRegion V ∩ ball x s
  have ave : ∃ᶠ z in 𝓝[ball 0 1] b, g z ∈ ball x s :=
    mapClusterPt_iff_frequently.mp cx _ (ball_mem_nhds x sp)
  obtain ⟨w,a,m⟩ := (ave.and_eventually self_mem_nhdsWithin).exists
  have different : w ≠ b := by
    rintro rfl
    exact (mem_ball_zero_iff.mp m).ne unit
  refine ⟨dist w b,dist_pos.mpr different,?_⟩
  intro r rp rd
  have close : ∀ᶠ z in 𝓝[ball 0 1] b, z ∈ ball b r :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ rp)
  obtain ⟨u,i,j,k⟩ := (ave.and_eventually (close.and self_mem_nhdsWithin)).exists
  have ct : ContinuousOn (fun y => dist (p y) b) S :=
    (continuous_id.dist continuous_const).comp_continuousOn (h.direct.continuousOn.mono inter_subset_left)
  have lo : dist (p (g u)) b ≤ r := by rw [h.right k];exact (mem_ball.mp j).le
  have hi : r ≤ dist (p (g w)) b := by rw [h.right m];exact rd.le
  obtain ⟨y,hy,eq⟩ := (approach_preconnected V sp near).intermediate_value
    ⟨h.into k,i⟩ ⟨h.into m,a⟩ ct ⟨lo,hi⟩
  exact ⟨p y,h.bij.mapsTo hy.1,eq,by rw [h.left hy.1];exact (mem_ball.mp hy.2).trans_le se⟩

#print axioms Pair.cluster_hit

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
