import KiwiLean.R404.Dec23CamiaRealSoft
import KiwiLean.R404.Dec23VolumeReadCore
/-! Genuine finite/infinite size test against a whole-plane component. This
elementary crop is bias-independent and sharp enough in the natural
zero-tilt window at every fixed exterior radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology


namespace VolumeRead
theorem true_excision (f:VolumeRead)(p:Icc (0:ℝ) 1){R:ℝ}(rp:0<R)(K:ℝ):
    |f.full p R-f.visible p R K|≤R^armExponent*(siteLaw p).real {w|EuclideanArm (K*R) w}:=by
  let μ:=siteLaw p
  let g:=fun w=>f.test (realSizeCard (R^volumeExponent) w)
  let h:=fun w=>f.test (clippedSiteVolume R K w)
  let E:Set Config:={w|EuclideanArm (K*R) w}
  let a:=E.indicator fun _=>(1:ℝ)
  have mE:MeasurableSet E:=measurableSet_euclideanArm _
  have ig:Integrable g μ:=f.integrable_test _ (realSizeCard_measurable _) p
  have ih:Integrable h μ:=f.integrable_test _ (clippedSiteVolume_measurable R K) p
  have ia:Integrable a μ:=(integrable_const 1).indicator mE
  have bound (w:Config):|g w-h w|≤a w:=by
    by_cases hit:w∈E
    · change |f.test _ - f.test _|≤E.indicator (fun _=>(1:ℝ)) w
      rw [Set.indicator_of_mem hit]
      exact abs_le.mpr ⟨by linarith only [(f.unit (realSizeCard (R^volumeExponent) w)).1,(f.unit (clippedSiteVolume R K w)).2],
        by linarith only [(f.unit (realSizeCard (R^volumeExponent) w)).2,(f.unit (clippedSiteVolume R K w)).1]⟩
    · have eq:realSizeCard (R^volumeExponent) w=clippedSiteVolume R K w:=by
        unfold clippedSiteVolume realSizeCard
        rw [←originVolume_eq_truncated_on_euclideanNoArm (R:=R) (K:=K) rp.le hit]
        rfl
      dsimp only [g,h,a]
      rw [Set.indicator_of_notMem hit,eq,sub_self,abs_zero]
  have sub:|(∫w,g w ∂μ)-(∫w,h w ∂μ)|≤μ.real E:=by
    rw [←integral_sub ig ih,←integral_indicator_one mE]
    exact abs_integral_le_integral_abs.trans (integral_mono (ig.sub ih).abs ia bound)
  change |R^armExponent*(∫w,g w ∂μ)-R^armExponent*(∫w,h w ∂μ)|≤R^armExponent*μ.real E
  rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  exact mul_le_mul_of_nonneg_left sub (Real.rpow_nonneg rp.le _)

#print axioms true_excision
end VolumeRead
end KiwiLean.R404.Triangular.RecordCross