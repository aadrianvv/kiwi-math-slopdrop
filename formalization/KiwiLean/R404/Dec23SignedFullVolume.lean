import KiwiLean.R404.Dec23HeavyRimCropGeometry
import KiwiLean.R404.Dec23VolumeReadCauchy
import KiwiLean.R404.Dec23SignedCommonWeak
import KiwiLean.R404.Dec23SignedCropPrices
/-! Genuine finite full-cluster intensities along a positive or negative
physical bias. Compactly supported area probes discard the true infinite
cluster, not just clusters exceeding the visible diameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.VolumeRead
open Set Filter Real Metric MeasureTheory Function ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem signed_common_full_read {ι σ:Type*}[Nonempty σ]{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:σ→ι→Icc (0:ℝ) 1){J:ℝ}(J0:0≤J)
    (caps:∀j,∀ᶠ n in l,|(p j n:ℝ)-(critical:ℝ)|≤J*(R n)^(-(3/4:ℝ)))
    {c:ℝ}(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (paper:CriticalPaperLimits centerDisk)
    (tags:∀{m:ℕ},0<m→∀y:Fin m→ℝ×ℝ,Injective (Fin.cons (0:ℝ×ℝ) y)→∃v:ℝ,∀j,
      Tendsto (fun n=>sampledTagMass (p j n) (R n) y) l (𝓝 v))
    (f:VolumeRead)(Z:ℝ)(support:∀x:ℝ,Z≤x→f.test x=0):
    ∃v:ℝ,∀j,Tendsto (fun n=>f.full (p j n) (R n)) l (𝓝 v):=by
  obtain ⟨U,k,Up,kp,C⟩:=critical_box_arms_from_disk_limit hc disk
  have crit (z:Site)(r:ℕ)(rp:0<r):
      k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm z r) ∧
      (siteLaw critical).real (fullPlaneArm z r)≤U*(r:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius rp]
    exact C r rp
  obtain ⟨q,qp,q1,cut⟩:=uniform_compact_crop kp Up.le crit
  obtain ⟨_,B,_,_,one⟩:=finite_crop_prices hc J0 disk paper 1
  refine common_compact_read (A:=B) inf p f qp q1 ?_ (cut f Z support) ?_
  · intro j
    filter_upwards [inf.eventually one,caps j] with n near cap
    exact (near _ cap).2
  · intro K _
    obtain ⟨A,_,A0,_,laws⟩:=finite_crop_prices hc J0 disk paper K
    have arms (j:σ):∀ᶠ n in l,radiusPrice (p j n) (R n) K A:=by
      filter_upwards [inf.eventually laws,caps j] with n near cap
      exact (near _ cap).1
    obtain ⟨v,V⟩:=signed_common_clipped_weak inf p K A0 arms tags
    refine ⟨∫x,f.quotient x ∂(v:Measure ℝ),fun j=>
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (V j) f.quotient).congr' ?_⟩
    filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
    rw [signedWeighted_integral _ rp _ _ f.quotient.continuous.measurable]
    simp only [mul_quotient,visible]

#print axioms signed_common_full_read
end KiwiLean.R404.Triangular.RecordCross.VolumeRead
