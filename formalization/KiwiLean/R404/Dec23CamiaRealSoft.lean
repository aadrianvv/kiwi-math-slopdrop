import KiwiLean.R404.Dec23CamiaSoftAperture
import KiwiLean.R404.Dec23CamiaProbeGeometry
import KiwiLean.R404.Dec23ScaleTailSqueeze
/-! Critical soft finite-volume tails at every real size scale versus the true Camia clipped occupation. Removing the Euclidean cutoff costs K^(−5/48), with no Fourier or RSW dependency. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

def realSizeCard (s:ℝ)(ω:Config):ℝ:=((clusterVolume ω).toNat:ℝ)/s
def realSoftTail (h:ℕ)(s:ℝ):ℝ:=s^(5/91:ℝ)*(∫ω,tailProbe h (realSizeCard s ω) ∂siteLaw critical)

theorem realSizeCard_measurable (s:ℝ):Measurable (realSizeCard s):=
  ((measurable_of_countable (fun z:ℕ∞=>(z.toNat:ℝ))).comp measurable_clusterVolume).div_const _

theorem realSoft_integrable (h:ℕ) (u:Config→ℝ) (mu:Measurable u):
    Integrable (fun ω=>tailProbe h (u ω)) (siteLaw critical):=
  (integrable_const 1).mono' ((continuous_tailProbe h).measurable.comp mu).aestronglyMeasurable
    (ae_of_all _ fun ω=>by rw [Real.norm_of_nonneg (tailProbe_bounds h _).1];exact (tailProbe_bounds h _).2)

theorem full_real_soft_error {R s:ℝ}(rp:0<R)(size:R^volumeExponent=s)(K:ℝ)(h:ℕ):
    |realSoftTail h s-clippedProbe K h R|≤R^armExponent*diskProb (K*R):=by
  let μ:=siteLaw critical
  let f:=fun ω=>tailProbe h (realSizeCard s ω)
  let g:=fun ω=>tailProbe h (clippedSiteVolume R K ω)
  let E:Set Config:={ω|EuclideanArm (K*R) ω}
  let a:=E.indicator fun _=>(1:ℝ)
  have mE:MeasurableSet E:=measurableSet_euclideanArm _
  have iF:Integrable f μ:=realSoft_integrable h _ (realSizeCard_measurable s)
  have iG:Integrable g μ:=realSoft_integrable h _ (clippedSiteVolume_measurable R K)
  have iA:Integrable a μ:=(integrable_const 1).indicator mE
  have bound (ω:Config):|f ω-g ω|≤a ω:=by
    by_cases H:ω∈E
    · change |tailProbe h (realSizeCard s ω)-tailProbe h (clippedSiteVolume R K ω)|≤E.indicator (fun _=>(1:ℝ)) ω
      rw [Set.indicator_of_mem H]
      exact abs_le.mpr ⟨by linarith only [(tailProbe_bounds h (realSizeCard s ω)).1,(tailProbe_bounds h (clippedSiteVolume R K ω)).2],
        by linarith only [(tailProbe_bounds h (realSizeCard s ω)).2,(tailProbe_bounds h (clippedSiteVolume R K ω)).1]⟩
    · have eq:realSizeCard s ω=clippedSiteVolume R K ω:=by
        unfold clippedSiteVolume realSizeCard
        rw [←originVolume_eq_truncated_on_euclideanNoArm (R:=R) (K:=K) rp.le H,size]
        rfl
      dsimp only [f,g,a]
      rw [Set.indicator_of_notMem H,eq,sub_self,abs_zero]
  have sub:|(∫ω,f ω ∂μ)-(∫ω,g ω ∂μ)|≤μ.real E:=by
    rw [←integral_sub iF iG,←integral_indicator_one mE]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF.sub iG).abs iA bound)
  have scale:s^(5/91:ℝ)=R^armExponent:=by
    rw [←size,←Real.rpow_mul rp.le];norm_num [armExponent,volumeExponent]
  change |s^(5/91:ℝ)*(∫ω,f ω ∂μ)-R^armExponent*(∫ω,g ω ∂μ)|≤R^armExponent*μ.real E
  rw [scale,←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  exact mul_le_mul_of_nonneg_left sub (Real.rpow_nonneg rp.le _)

theorem real_soft_camia_limit {c:ℝ}(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (raw:CamiaWholePlaneMultipoints) (h:ℕ):
    ∃A:ℝ,Tendsto (realSoftTail h) atTop (𝓝 A):=by
  let e:=fun j:ℕ=>2*c*(j:ℝ)^(-armExponent)+(j:ℝ)⁻¹
  have zero:Tendsto e atTop (𝓝 0):=by
    simpa only [e,Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).comp tendsto_natCast_atTop_atTop).const_mul (2*c)).add
        nat_inv_for_squeeze
  apply scalar_limit_from_filter_balls _ e zero
  intro j jp
  let K:ℝ:=(j:ℝ)
  let R:=fun s:ℝ=>s^(1/volumeExponent)
  have Kp:0<K:=Nat.cast_pos.mpr jp
  have inf:Tendsto R atTop atTop:=tendsto_rpow_atTop (by norm_num [volumeExponent])
  have infK:Tendsto (fun s:ℝ=>K*R s) atTop atTop:=(tendsto_const_mul_atTop_of_pos Kp).mpr inf
  obtain ⟨A,lim⟩:=camia_clippedProbe_limit hc disk raw K h
  refine ⟨A,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (lim.comp inf) (K⁻¹) (inv_pos.mpr Kp),
    (disk.comp infK).eventually (eventually_lt_nhds (show c<2*c by linarith)),eventually_gt_atTop (0:ℝ)] with s cl near sp
  have rp:0<R s:=Real.rpow_pos_of_pos sp _
  have sz:(R s)^volumeExponent=s:=by dsimp only [R];rw [←Real.rpow_mul sp.le,div_mul_cancel₀ _ (by norm_num [volumeExponent]:volumeExponent≠0),Real.rpow_one]
  have radius:(R s)^armExponent*diskProb (K*R s)≤2*c*K^(-armExponent):=by
    have H:=mul_le_mul_of_nonneg_right near.le (Real.rpow_nonneg Kp.le (-armExponent))
    change (K*R s)^armExponent*diskProb (K*R s)*K^(-armExponent)≤_ at H
    rw [Real.mul_rpow Kp.le rp.le] at H
    rw [Real.rpow_neg Kp.le] at H ⊢
    convert H using 1 <;> field_simp [(Real.rpow_pos_of_pos Kp armExponent).ne']
  have price:=(full_real_soft_error rp sz K h).trans radius
  change dist (clippedProbe K h (R s)) A<K⁻¹ at cl
  rw [Real.dist_eq] at cl
  exact (abs_sub_le (realSoftTail h s) (clippedProbe K h (R s)) A).trans (add_le_add price cl.le)

#print axioms full_real_soft_error
#print axioms real_soft_camia_limit
end KiwiLean.R404.Triangular.RecordCross
end
