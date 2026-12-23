import KiwiLean.R404.Dec23CamiaSizeBiased
import KiwiLean.R404.Dec23CamiaClippedVolume

/-! A true soft finite-size tail observable of clipped cluster cardinality.
The ordinate is bounded at 0 and ∞. A finite Euclidean radius excision
costs only the literal critical disk event; no assertion about boundary
atoms of a scaling limit is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

private theorem probeDiv_bounds (h:ℕ) (u:ℝ):0≤tailProbe h u/max 1 u ∧ tailProbe h u/max 1 u≤1:=by
  have p:0<max 1 u:=(by norm_num:(0:ℝ)<1).trans_le (le_max_left _ _)
  exact ⟨div_nonneg (tailProbe_bounds h u).1 p.le,(div_le_one p).mpr ((tailProbe_bounds h u).2.trans (le_max_left _ _))⟩

def tailProbeQuot (h:ℕ):BoundedContinuousFunction ℝ ℝ:=
  BoundedContinuousFunction.mkOfBound ⟨fun u=>tailProbe h u/max 1 u,
    (continuous_tailProbe h).div (continuous_const.max continuous_id) (fun u=>
      ((by norm_num:(0:ℝ)<1).trans_le (le_max_left 1 u)).ne')⟩ 1 fun x y=>by
    change dist (tailProbe h x/max 1 x) (tailProbe h y/max 1 y)≤_
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [(probeDiv_bounds h x).1,(probeDiv_bounds h y).2],
                       by linarith only [(probeDiv_bounds h x).2,(probeDiv_bounds h y).1]⟩

theorem mul_tailProbeQuot (h:ℕ) (u:ℝ):u*tailProbeQuot h u=tailProbe h u:=by
  change u*(tailProbe h u/max 1 u)=tailProbe h u
  by_cases H:u≤1
  · rw [tailProbe_zero h H,zero_div,mul_zero]
  · have U:0<u:=lt_trans (by norm_num) (lt_of_not_ge H)
    rw [max_eq_right (lt_of_not_ge H).le]
    field_simp [U.ne']

theorem camia_clippedProbe_limit {c:ℝ}(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (raw:CamiaWholePlaneMultipoints) (K:ℝ) (h:ℕ):
    ∃A:ℝ,Tendsto (clippedProbe K h) atTop (𝓝 A):=by
  obtain ⟨v,W⟩:=camiaWeighted_weak hc disk raw K
  refine ⟨_,(FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp W (tailProbeQuot h)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  rw [camiaWeighted_integral rp K _ (tailProbeQuot h).continuous.measurable]
  simp only [mul_tailProbeQuot,clippedProbe]

#print axioms camia_clippedProbe_limit
end KiwiLean.R404.Triangular.RecordCross
end
