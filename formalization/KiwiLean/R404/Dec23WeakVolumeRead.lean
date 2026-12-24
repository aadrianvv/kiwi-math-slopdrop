import KiwiLean.R404.Dec23CroppedSoftChange
import KiwiLean.R404.Dec23SignedWeightedMeasures
/-! Genuine soft full-volume tests. Two actual measures have the same
thermodynamic answer if their ordinary volume-biased fixed-box laws agree
and their normalized one-arm costs vanish as the outer radius recedes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
namespace VolumeRead

theorem visible_eq (f:VolumeRead)(p:Icc (0:ℝ) 1){R:ℝ}(rp:0<R)(K:ℝ):
    (∫x,f.quotient x ∂(signedWeightedLaw p R K:Measure ℝ))=f.visible p R K:=by
  rw [signedWeighted_integral p rp K _ f.quotient.continuous.measurable]
  simp only [mul_quotient,visible]

theorem visible_change {ι:Type*}{l:Filter ι}(f:VolumeRead){R:ι→ℝ}(inf:Tendsto R l atTop)
    (p q:ι→Icc (0:ℝ) 1)(K:ℝ){v:FiniteMeasure ℝ}
    (P:Tendsto (fun n=>signedWeightedLaw (p n) (R n) K) l (𝓝 v))
    (Q:Tendsto (fun n=>signedWeightedLaw (q n) (R n) K) l (𝓝 v)):
    Tendsto (fun n=>f.visible (p n) (R n) K-f.visible (q n) (R n) K) l (𝓝 0):=by
  have H:=(FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp P f.quotient).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp Q f.quotient)
  rw [sub_self] at H
  refine H.congr' ?_
  filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
  exact congrArg₂ (·-·) (f.visible_eq _ rp _) (f.visible_eq _ rp _)

theorem full_change {ι:Type*}{l:Filter ι}(f:VolumeRead){R:ι→ℝ}(inf:Tendsto R l atTop)
    (p q:ι→Icc (0:ℝ) 1){c:ℝ}
    (readout:∀K:ℝ,0<K→Tendsto (fun n=>f.visible (p n) (R n) K-f.visible (q n) (R n) K) l (𝓝 0))
    (pEscape:∀K:ℝ,0<K→Tendsto (fun n=>(R n)^armExponent*(siteLaw (p n)).real {w|EuclideanArm (K*R n) w}) l (𝓝 (K^(-armExponent)*c)))
    (qEscape:∀K:ℝ,0<K→Tendsto (fun n=>(R n)^armExponent*(siteLaw (q n)).real {w|EuclideanArm (K*R n) w}) l (𝓝 (K^(-armExponent)*c))):
    Tendsto (fun n=>f.full (p n) (R n)-f.full (q n) (R n)) l (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have far:Tendsto (fun K:ℝ=>K^(-armExponent)*c) atTop (𝓝 0):=by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).mul_const c
  obtain ⟨K,small,Kp⟩:=((far.eventually (Iio_mem_nhds (show (0:ℝ)<ε/8 by positivity))).and
     (eventually_gt_atTop (0:ℝ))).exists
  have strict:K^(-armExponent)*c<ε/4:=by linarith only [small,ep]
  filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ)),(pEscape K Kp).eventually (Iio_mem_nhds strict),
    (qEscape K Kp).eventually (Iio_mem_nhds strict),Metric.tendsto_nhds.mp (readout K Kp) (ε/4) (by positivity)]
    with n rp pC qC vC
  rw [Real.dist_eq,sub_zero] at vC ⊢
  let r:=R n
  let a:=f.full (p n) r
  let b:=f.visible (p n) r K
  let x:=f.visible (q n) r K
  let y:=f.full (q n) r
  have le:|a-y|≤|a-b|+|b-x|+|x-y|:=by
    calc _≤|a-b|+|b-y|:=abs_sub_le _ _ _
         _≤_ :=by linarith only [abs_sub_le b x y]
  have C₁: |a-b|<ε/4:=(f.true_excision _ rp _).trans_lt pC
  have C₂: |x-y|<ε/4:=by rw [abs_sub_comm];exact (f.true_excision _ rp _).trans_lt qC
  change |a-y|<ε
  change |b-x|<ε/4 at vC
  linarith only [le,C₁,C₂,vC,ep]

#print axioms visible_change
#print axioms full_change
end VolumeRead
end KiwiLean.R404.Triangular.RecordCross