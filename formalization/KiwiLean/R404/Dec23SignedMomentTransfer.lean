import KiwiLean.R404.Dec23CamiaClippedMoments
/-! Transferring ordinary, unconditioned many-point connectivity to
differences of the true clipped volume moments at arbitrary varying
Bernoulli biases. Every probe is on the physical lattice; neither a
conditioned area limit nor uniform integrability of the cluster is a premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Function Real KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def sampledTagMass (p:Icc (0:ℝ) 1) (R:ℝ) {m:ℕ} (y:Fin m→ℝ×ℝ):ℝ:=
  R^(armExponent*((m+1:ℕ):ℝ))*(siteLaw p).real (jointOrigin (Fin.cons 0 (fun j=>latticeFloorSite R (y j))))

theorem crop_step_variation {R:ℝ}(rp:0<R)(K:ℝ)(p q:Icc (0:ℝ) 1){m:ℕ}(y:Fin m→ℝ×ℝ):
    |wholePlaneJointStep p R K m y-wholePlaneJointStep q R K m y|≤
    |sampledTagMass p R y-sampledTagMass q R y|:=by
  simp only [wholePlaneJointStep,latticeTupleStep_eq_floor rp]
  split
  · exact le_rfl
  · simpa only [sub_self,abs_zero] using abs_nonneg (sampledTagMass p R y-sampledTagMass q R y)

def radiusPrice (p:Icc (0:ℝ) 1)(R K A:ℝ):Prop:=
  ∀d:ℕ,0<d→(d:ℝ)≤euclideanCutoffBoxScale K*R/2→
    (siteLaw p).real {w|(d:ℝ≥0∞)≤clusterRadius w}≤A*(d:ℝ)^(-armExponent)

theorem signed_clipped_moment_change {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p q:ι→Icc (0:ℝ) 1)(K:ℝ){m:ℕ}(mp:0<m){A:ℝ}(A0:0≤A)
    (arms:∀ᶠ n in l,radiusPrice (p n) (R n) K A ∧ radiusPrice (q n) (R n) K A)
    (tags:∀y:Fin m→ℝ×ℝ,Injective (Fin.cons (0:ℝ×ℝ) y)→
        Tendsto (fun n=>|sampledTagMass (p n) (R n) y-sampledTagMass (q n) (R n) y|) l (𝓝 0)):
    Tendsto (fun n=>(R n)^armExponent*((∫w,clippedSiteVolume (R n) K w^m ∂siteLaw (p n))-
      ∫w,clippedSiteVolume (R n) K w^m ∂siteLaw (q n))) l (𝓝 0):=by
  let B:=⌈euclideanCutoffBoxScale K+1⌉₊
  let g:=continuumNeighborMajorant (m:=m) B (wholePlaneMajorantConst A)
  let delta:=fun n y=>wholePlaneJointStep (p n) (R n) K m y-wholePlaneJointStep (q n) (R n) K m y
  have pos:=inf.eventually (eventually_gt_atTop (0:ℝ))
  have pt:∀ᵐ y:Fin m→ℝ×ℝ ∂volume,Tendsto (fun n=>delta n y) l (𝓝 0):=by
    filter_upwards [ae_anchoredCoordinates_injective m] with y inj
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun n=>norm_nonneg _)) _ (tags y inj)
    filter_upwards [pos] with n rp
    exact crop_step_variation rp K (p n) (q n) y
  have dom:∀ᶠ n in l,∀ᵐ y:Fin m→ℝ×ℝ ∂volume,‖delta n y‖≤g y+g y:=by
    filter_upwards [inf.eventually (eventually_ge_atTop (1:ℝ)),arms] with n r1 costs
    filter_upwards [ae_anchoredCoordinates_injective m] with y inj
    have single (v:Icc (0:ℝ) 1)(cap:radiusPrice v (R n) K A):‖wholePlaneJointStep v (R n) K m y‖≤g y:=by
      have nn:0≤wholePlaneJointStep v (R n) K m y:=latticeTupleStep_nonneg _ _ _ _ (fun x=>mul_nonneg (Real.rpow_nonneg (by linarith:0≤R n) _) measureReal_nonneg) y
      rw [Real.norm_of_nonneg nn]
      exact wholePlaneJointStep_le_majorant v r1 mp (Nat.le_ceil _) A0 cap inj
    exact (norm_sub_le ..).trans (add_le_add (single _ costs.1) (single _ costs.2))
  have gm:Integrable g:=integrable_continuumNeighborMajorant ..
  have meas:∀ᶠ n in l,AEStronglyMeasurable (delta n) volume:=
    Eventually.of_forall fun n=>((measurable_latticeTupleStep ..).sub (measurable_latticeTupleStep ..)).aestronglyMeasurable
  have H:=tendsto_integral_filter_of_dominated_convergence (fun y=>g y+g y) meas dom (gm.add gm) pt
  rw [integral_zero] at H
  refine H.congr' ?_
  filter_upwards [pos] with n rp
  rw [show (∫y,delta n y)=(∫y,wholePlaneJointStep (p n) (R n) K m y)-∫y,wholePlaneJointStep (q n) (R n) K m y from
     integral_sub (integrable_latticeTupleStep rp ..) (integrable_latticeTupleStep rp ..),
     whole_plane_integral_equals_moment rp K (p n) mp,whole_plane_integral_equals_moment rp K (q n) mp,mul_sub]

#print axioms signed_clipped_moment_change
end KiwiLean.R404.Triangular.RecordCross
