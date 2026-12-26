import KiwiLean.R404.TileGlobalLog
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A bounded normal family on variable domains. A single
ultrafilter works for a family of embeddings and for their inverses
on the growing image domains. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {ι : Type*} {U : Set ℂ} {M : ℝ} {F : ι → ℂ → ℂ} {l : Filter ι}

def Regular (F : ι → ℂ → ℂ) (l : Filter ι) (U : Set ℂ) (M : ℝ) :=
  ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧
    ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball z r) ∧ ∀ w ∈ ball z r, ‖F i w‖ ≤ M

theorem Regular.point {u : Ultrafilter ι} (h : Regular F u U M) (z : ℂ) (hz : z ∈ U) :
    ∃ a : ℂ, Tendsto (fun i => F i z) u (𝓝 a) := by
  obtain ⟨_,rp,_,e⟩ := h z hz
  obtain ⟨a,_,t⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds'
    (Ultrafilter.map (fun i => F i z) u) (by
      apply Ultrafilter.mem_map.mpr
      exact e.mono fun i hi => mem_closedBall_zero_iff.mpr (hi.2 z (mem_ball_self rp)))
  exact ⟨a,t⟩

theorem Regular.uniform [l.NeBot] (h : Regular F l U M)
    {f : ℂ → ℂ} (pt : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε ep z hz
  obtain ⟨r,rp,sub,e⟩ := h z hz
  have B : ∀ᶠ i in l, ∀ w ∈ ball z r, dist (F i w) (F i z) ≤ (M+M)/r*dist w z := by
    filter_upwards [e] with i hi w hw
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hi.1 _ hw
    intro v hv
    exact mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
      (add_le_add (hi.2 v hv) (hi.2 z (mem_ball_self rp))))
  let S := {w : ℂ | (M+M)/r*dist w z < ε/3}
  have sm : S ∈ 𝓝 z := by
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simp only [dist_self,mul_zero]; positivity : (M+M)/r*dist z z < ε/3)
  refine ⟨ball z r ∩ S,mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ rp) sm),?_⟩
  filter_upwards [B,(Metric.tendsto_nhds.mp (pt z hz) (ε/3) (by positivity))] with i hi c w hw
  have t := (pt w (sub hw.1)).dist (pt z hz)
  have a := le_of_tendsto t (B.mono fun _ k => k w hw.1)
  have d : (M+M)/r*dist w z < ε/3 := hw.2
  have b := hi w hw.1
  rw [dist_comm (F i z)] at c
  rw [dist_comm (F i w)] at b
  linarith only [a,b,c,d,dist_triangle (f w) (f z) (F i w),dist_triangle (f z) (F i z) (F i w)]

theorem Regular.normal {u : Ultrafilter ι} (h : Regular F u U M) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f u U ∧ DifferentiableOn ℂ f U := by
  choose! f hf using h.point
  have lim := h.uniform hf
  refine ⟨f,lim,?_⟩
  intro z hz
  obtain ⟨r,rp,sub,e⟩ := h z hz
  have diff := (lim.mono sub).differentiableOn (e.mono fun _ hi => hi.1) isOpen_ball
  exact (diff.differentiableAt (ball_mem_nhds z rp)).differentiableWithinAt

#print axioms Regular.normal
end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
