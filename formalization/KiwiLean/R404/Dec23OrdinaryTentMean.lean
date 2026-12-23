import KiwiLean.R404.Dec23ActualTentExpectation
import KiwiLean.R404.Dec23TentMeshRounding
/-! Since 5/91 < 1, replacing the moving integer-width tent by its *fixed
ordinary continuous limiting function* costs o(1) even after the root
normalization. In particular no hard-area level of a continuum law has
to be declared atomless. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology BigOperators Classical

def areaTemplate (n:ℕ)(v:ℝ)(ω:Config):ℝ:=
  volumeTent ((((clusterVolume ω).toNat:ℝ)/(n:ℝ)-1)/v)

private theorem template_integrable (p:Icc (0:ℝ) 1)(f:ℕ∞→ℝ):
    Integrable (fun ω=>volumeTent (f (clusterVolume ω))) (siteLaw p):=by
  have M:Measurable f:=measurable_of_countable f
  apply (integrable_const (1:ℝ)).mono' (volumeTent_cont.measurable.comp (M.comp measurable_clusterVolume)).aestronglyMeasurable
  apply Eventually.of_forall;intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem integral_template_rounding (p:Icc (0:ℝ) 1){n:ℕ}{v:ℝ}(np:0<n)(vp:0<v)(width:0<physicalTentWidth n v):
    |tentPacket n (physicalTentWidth n v) p-∫ω,areaTemplate n v ω ∂siteLaw p|≤2/(physicalTentWidth n v:ℝ):=by
  let w:=physicalTentWidth n v
  have I:Integrable (clusterTent n w) (siteLaw p):=template_integrable p (fun k=>((k.toNat:ℝ)-(n:ℝ))/(w:ℝ))
  have J:Integrable (areaTemplate n v) (siteLaw p):=template_integrable p (fun k=>((k.toNat:ℝ)/(n:ℝ)-1)/v)
  rw [←integral_clusterTent p n width,←integral_sub I J]
  calc _≤∫ω,|clusterTent n w ω-areaTemplate n v ω| ∂siteLaw p:=abs_integral_le_integral_abs
       _≤∫_ω:Config,2/(w:ℝ) ∂siteLaw p:=integral_mono (I.sub J).abs (integrable_const _) (fun ω=>fixed_tent_error np vp width _)
       _= _:=by simp

def positiveTentWidth (h:ℕ):ℝ:=1/(4*(h:ℝ))

structure OrdinaryTentMean (x:ℝ)(h:ℕ) where
  intensity:ℝ
  law:∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
    Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
    Tendsto (fun n=>(m n:ℝ)^(5/91:ℝ)*(∫ω,areaTemplate (m n) (positiveTentWidth h) ω ∂siteLaw (p n))) atTop (𝓝 intensity)

theorem OrdinaryTentMean.lattice {x:ℝ}{h:ℕ}(H:OrdinaryTentMean x h)(hp:0<h)
    (m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1)(grow:Tendsto m atTop atTop)
    (ang:Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)):
    Tendsto (fun n=>(m n:ℝ)^(96/91:ℝ)*tentPacket (m n) (physicalTentWidth (m n) (positiveTentWidth h)) (p n)/
       (physicalTentWidth (m n) (positiveTentWidth h):ℝ)) atTop (𝓝 (H.intensity/positiveTentWidth h)):=by
  let v:=positiveTentWidth h
  have vp:0<v:=by dsimp only [v,positiveTentWidth];positivity
  let w:=fun n=>physicalTentWidth (m n) v
  have pack:Tendsto (fun n=>(m n:ℝ)^(5/91:ℝ)*tentPacket (m n) (w n) (p n)) atTop (𝓝 H.intensity):=by
    apply (H.law m p grow ang).congr_dist
    apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ ((normalized_tent_rounding vp).comp grow)
    filter_upwards [grow.eventually_gt_atTop 0,grow.eventually (physical_width_positive vp)] with n np wp
    rw [Real.dist_eq]
    change |(m n:ℝ)^(5/91:ℝ)*_-(m n:ℝ)^(5/91:ℝ)*_|≤_
    rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (integral_template_rounding (p n) np vp wp) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply (pack.div ((physical_width_ratio vp).comp grow) vp.ne').congr'
  filter_upwards [grow.eventually_gt_atTop 0,grow.eventually (physical_width_positive vp)] with n np wp
  have mp:0<(m n:ℝ):=Nat.cast_pos.mpr np
  have wpos:0<(w n:ℝ):=Nat.cast_pos.mpr wp
  change ((m n:ℝ)^(5/91:ℝ)*tentPacket (m n) (w n) (p n))/((w n:ℝ)/(m n:ℝ))=_
  have eq:(m n:ℝ)^(5/91:ℝ)*(m n:ℝ)=(m n:ℝ)^(96/91:ℝ):=by
    rw [←Real.rpow_add_one mp.ne'];norm_num
  rw [←eq];field_simp [mp.ne',wpos.ne'];ring

#print axioms integral_template_rounding
#print axioms OrdinaryTentMean.lattice
end KiwiLean.R404.Triangular.RecordCross
end
