import KiwiLean.R404.TileCluster
import Mathlib.Topology.ExtendFrom

/-! A small-diameter crosscut rules out two distinct cluster
values. Compactness then gives a continuous extension of the inverse
Riemann map over the entire closed disk. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site} {p g : ℂ → ℂ} {b x y : ℂ}

theorem Pair.unique (h : Pair V p g) (unit : ‖b‖ = 1)
    (cx : MapClusterPt x (𝓝[ball 0 1] b) g) (cy : MapClusterPt y (𝓝[ball 0 1] b) g) :
    x = y := by
  by_contra ne
  have ep : 0 < dist x y / 4 := by have := dist_pos.mpr ne;positivity
  obtain ⟨A,ap,u⟩ := h.cluster_hit unit cx ep
  obtain ⟨B,bp,v⟩ := h.cluster_hit unit cy ep
  obtain ⟨R,rp,cap⟩ := (bounded h.dom).subset_ball_lt 0 0
  obtain ⟨r,q,le,cut⟩ := small_cut h.back h.right.injOn
    (fun _ hz => cap (h.into hz)) rp unit (lt_min ap bp) ep
  obtain ⟨z,a,i,m⟩ := u r q (lt_min_iff.mp le).1
  obtain ⟨w,c,j,n⟩ := v r q (lt_min_iff.mp le).2
  rw [dist_comm (g z)] at m
  linarith only [ep,m,n,cut z a w c i j,dist_triangle x (g z) y,dist_triangle (g z) (g w) y]

theorem Pair.limit (h : Pair V p g) (hb : b ∈ closedBall (0:ℂ) 1) :
    ∃ x, Tendsto g (𝓝[ball 0 1] b) (𝓝 x) := by
  rcases (mem_closedBall_zero_iff.mp hb).eq_or_lt with unit|lt
  · have cl : b ∈ closure (ball (0:ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    have nb := mem_closure_iff_nhdsWithin_neBot.mp cl
    have comp : IsCompact (closure (tileRegion V)) := (bounded h.dom).isCompact_closure
    have mem : ∀ᶠ z in 𝓝[ball 0 1] b, g z ∈ closure (tileRegion V) :=
      Eventually.mono self_mem_nhdsWithin fun _ hz => subset_closure (h.into hz)
    obtain ⟨x,_,cx⟩ := comp.exists_mapClusterPt_of_frequently mem.frequently
    exact ⟨x,comp.tendsto_nhds_of_unique_mapClusterPt mem fun _ _ c => h.unique unit c cx⟩
  exact ⟨g b,h.back.continuousOn b (mem_ball_zero_iff.mpr lt)⟩

theorem extended (dom : Domain V) :
    ∃ p g, Pair V p g ∧ ContinuousOn g (closedBall 0 1) := by
  obtain ⟨p,g,z,d,j,b,a⟩ := riemann dom
  have h : Pair V p g := ⟨dom,z,d,j,b,a⟩
  have eq := extendFrom_extends b.continuousOn
  refine ⟨p,extendFrom (ball 0 1) g,⟨dom,z,d,j,b.congr eq,?_⟩,?_⟩
  · intro x hx
    rw [eq _ (j.mapsTo hx),a hx]
  exact continuousOn_extendFrom (by rw [closure_ball _ one_ne_zero]) fun _ m => h.limit m

#print axioms extended

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
