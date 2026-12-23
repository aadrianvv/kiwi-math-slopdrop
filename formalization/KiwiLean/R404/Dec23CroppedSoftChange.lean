import KiwiLean.R404.Dec23CamiaRealSoft
/-! Genuine finite/infinite size test against a whole-plane component. This
elementary crop is bias-independent and sharp enough in the natural
zero-tilt window at every fixed exterior radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

structure VolumeRead where
  test:ℝ→ℝ
  continuous:Continuous test
  unit:∀x,0≤test x ∧ test x≤1
  off:∀x,x≤1→test x=0

namespace VolumeRead
def quotient (f:VolumeRead):BoundedContinuousFunction ℝ ℝ:=
  BoundedContinuousFunction.mkOfBound ⟨fun x=>f.test x/max 1 x,
    f.continuous.div (continuous_const.max continuous_id) (fun x=>
      ((by norm_num:(0:ℝ)<1).trans_le (le_max_left 1 x)).ne')⟩ 1 fun x y=>by
    have H (u:ℝ):0≤f.test u/max 1 u ∧ f.test u/max 1 u≤1:=by
      have pos:0<max 1 u:=zero_lt_one.trans_le (le_max_left _ _)
      exact ⟨div_nonneg (f.unit _).1 pos.le,(div_le_one pos).mpr ((f.unit _).2.trans (le_max_left _ _))⟩
    change dist (f.test x/max 1 x) (f.test y/max 1 y)≤_
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [(H x).1,(H y).2],by linarith only [(H x).2,(H y).1]⟩
theorem mul_quotient (f:VolumeRead)(x:ℝ):x*f.quotient x=f.test x:=by
  change x*(f.test x/max 1 x)=f.test x
  by_cases sm:x≤1
  · rw [f.off _ sm,zero_div,mul_zero]
  · have xp:0<x:=zero_lt_one.trans (lt_of_not_ge sm)
    rw [max_eq_right (lt_of_not_ge sm).le]
    field_simp [xp.ne']
theorem integrable_test (f:VolumeRead)(u:Config→ℝ)(mu:Measurable u)(p:Icc (0:ℝ) 1):
    Integrable (fun w=>f.test (u w)) (siteLaw p):=
  (integrable_const 1).mono' (f.continuous.measurable.comp mu).aestronglyMeasurable
    (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (f.unit _).1];exact (f.unit _).2)

def visible (f:VolumeRead)(p:Icc (0:ℝ) 1)(R K:ℝ):ℝ:=
  R^armExponent*(∫w,f.test (clippedSiteVolume R K w) ∂siteLaw p)
def full (f:VolumeRead)(p:Icc (0:ℝ) 1)(R:ℝ):ℝ:=
  R^armExponent*(∫w,f.test (realSizeCard (R^volumeExponent) w) ∂siteLaw p)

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