import KiwiLean.R404.DriveOscBound

/-! Asymptotic equicontinuity yields a continuous uniform
ultralimit on an arbitrary fixed compact time horizon. Only the
limit is required to be continuous. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Calm
variable {T : ℝ} {a : ℕ → ℝ → ℝ} (h : Calm T a)
include h

theorem uniform {u : Ultrafilter ℕ} (tail : (u : Filter ℕ) ≤ atTop) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) ∧ TendstoUniformlyOn a f u (Icc 0 T) := by
  choose! f limit using fun t ht => h.point tail (t:=t) ht
  have respect {δ e : ℝ} (good : ∀ᶠ n in atTop, Osc T e δ (a n))
      {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (near : dist x y < δ) :
      dist (f x) (f y) ≤ e := by
    apply le_of_tendsto ((limit x hx).dist (limit y hy))
    filter_upwards [good.filter_mono tail] with n hn
    rw [Real.dist_eq] at near ⊢
    exact hn x hx y hy near.le
  refine ⟨f,Metric.continuousOn_iff.mpr ?_,?_⟩
  · intro y hy ε ep
    obtain ⟨δ,p,good⟩ := h.2 (ε/2) (by positivity)
    exact ⟨δ,p,fun _ hx near => (respect good hx hy near).trans_lt (by linarith)⟩
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε ep x hx
  obtain ⟨δ,p,good⟩ := h.2 (ε/4) (by positivity)
  refine ⟨ball x δ ∩ Icc 0 T,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p))
    self_mem_nhdsWithin,?_⟩
  filter_upwards [good.filter_mono tail,Metric.tendsto_nhds.mp (limit x hx) (ε/4)
    (by positivity)] with n hn close y hy
  have small := mem_ball.mp hy.1
  have a1 := respect good hy.2 hx small
  have a2 : dist (a n x) (a n y) ≤ ε/4 := by
    rw [dist_comm,Real.dist_eq]
    rw [Real.dist_eq] at small
    exact hn y hy.2 x hx small.le
  rw [dist_comm] at close
  linarith only [a1,a2,close,ep,dist_triangle (f y) (f x) (a n y),
    dist_triangle (f x) (a n x) (a n y)]

end Calm
#print axioms Calm.uniform

end
end KiwiLean.R404.Triangular.Drive
