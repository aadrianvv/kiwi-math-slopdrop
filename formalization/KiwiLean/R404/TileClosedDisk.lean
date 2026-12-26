import KiwiLean.R404.TileExtension
import KiwiLean.R404.TileSeparator

/-! The continuous inverse on the closed disk is onto the
closed tile domain. Its fibers over interior points are singletons. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site} {p g : ℂ → ℂ} {z : ℂ}

structure Extended (V : Set Site) (p g : ℂ → ℂ) : Prop extends Pair V p g where
  cont : ContinuousOn g (closedBall 0 1)

theorem Extended.sub (h : Extended V p g) : MapsTo g (closedBall 0 1) (closure (tileRegion V)) := by
  rw [← closure_ball _ one_ne_zero]
  exact h.into.closure_of_continuousOn (by rw [closure_ball _ one_ne_zero];exact h.cont)

theorem Extended.onto (h : Extended V p g) : SurjOn g (closedBall 0 1) (closure (tileRegion V)) := by
  apply closure_minimal _ ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed
  exact fun x hx => ⟨p x,ball_subset_closedBall (h.bij.mapsTo hx),h.left hx⟩

theorem Extended.on_interior (h : Extended V p g)
    (hz : z ∈ closedBall (0:ℂ) 1) (m : g z ∈ tileRegion V) : p (g z) = z := by
  have nb : (𝓝[ball 0 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rwa [closure_ball _ one_ne_zero])
  have ct := h.direct.continuousOn.continuousAt
    ((show IsOpen (tileRegion V) from isOpen_interior).mem_nhds m)
  have w : Tendsto (p ∘ g) (𝓝[ball 0 1] z) (𝓝 (p (g z))) :=
    ct.tendsto.comp ((h.cont z hz).mono ball_subset_closedBall)
  exact tendsto_nhds_unique w ((tendsto_id.mono_left nhdsWithin_le_nhds) |>.congr'
    (by filter_upwards [self_mem_nhdsWithin] with w hw using (h.right hw).symm))

theorem Extended.approach (h : Extended V p g) (hz : z ∈ closedBall (0:ℂ) 1)
    {A : Set ℂ} (op : IsOpen A) (hit : z ∈ A) {r : ℝ} (rp : 0 < r) :
    ∃ y ∈ tileRegion V ∩ ball (g z) r, p y ∈ A := by
  have nb : (𝓝[ball 0 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rwa [closure_ball _ one_ne_zero])
  have e : ∀ᶠ w in 𝓝[ball 0 1] z, g w ∈ ball (g z) r :=
    ((h.cont z hz).mono ball_subset_closedBall).eventually (ball_mem_nhds _ rp)
  have a : ∀ᶠ w in 𝓝[ball 0 1] z, w ∈ A := mem_nhdsWithin_of_mem_nhds (op.mem_nhds hit)
  obtain ⟨w,i,j,k⟩ := (e.and (a.and self_mem_nhdsWithin)).exists
  exact ⟨g w,⟨h.into k,i⟩,by rwa [h.right k]⟩

#print axioms Extended.on_interior
#print axioms Extended.approach

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
