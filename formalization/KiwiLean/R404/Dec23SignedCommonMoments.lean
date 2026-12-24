import KiwiLean.R404.Dec23SignedMomentTransfer
/-! Genuine ordinary all-k connection limits with a common signed state
determine every clipped-volume moment for every path with that state. All
flags, marks and the collision majorant refer to the unconditioned lattice;
no marks of cluster area, supercritical escape assumption or tilted moment
limit is supplied. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function Finset KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

private theorem grid_site_box {R:ℝ} (rp:0<R) (K:ℝ) (y:ℝ×ℝ):
    latticeFloorSite R y∈latticeBox (K*R) ↔ ‖roundedCoordinates R y‖≤K:=by
  change (siteRadius (latticeFloorSite R y):ℝ)≤K*R ↔ _
  rw [roundedCoordinates,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr rp.le),norm_latticeCoordinates,
    ←div_eq_inv_mul,div_le_iff₀ rp]

private theorem null_box_faces (K:ℝ) (m:ℕ):∀ᵐ y:Fin m→ℝ×ℝ ∂volume,∀i,‖y i‖≠K:=by
  have H:∀ᵐ z:ℝ×ℝ ∂volume,z∈(Metric.sphere 0 K)ᶜ:=by
    rw [ae_iff]
    simpa only [mem_compl_iff,not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume:Measure (ℝ×ℝ)) 0 K
  have B:∀ᵐ z:ℝ×ℝ ∂volume,‖z‖≠K:=by simpa only [Metric.mem_sphere,mem_compl_iff,dist_zero_right] using H
  rw [volume_pi]
  apply eventually_all.mpr
  intro i
  have E:Tendsto (Function.eval i) (ae (Measure.pi (fun _:Fin m=>(volume:Measure (ℝ×ℝ))))) (ae (volume:Measure (ℝ×ℝ))):=Measure.tendsto_eval_ae_ae
  exact E.eventually B



theorem common_signed_clipped_moment {ι σ:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:σ→ι→Icc (0:ℝ) 1)(K:ℝ){m:ℕ}(mp:0<m){A:ℝ}(A0:0≤A)
    (arms:∀j,∀ᶠ n in l,radiusPrice (p j n) (R n) K A)
    (tags:∀y:Fin m→ℝ×ℝ,Injective (Fin.cons (0:ℝ×ℝ) y)→∃v:ℝ,∀j,
      Tendsto (fun n=>sampledTagMass (p j n) (R n) y) l (𝓝 v)):
    ∃v:ℝ,∀j,Tendsto (fun n=>(R n)^armExponent*∫w,clippedSiteVolume (R n) K w^m ∂siteLaw (p j n)) l (𝓝 v):=by
  let T:=euclideanCutoffBoxScale K
  let B:=⌈T+1⌉₊
  let Y:=fun y:Fin m→ℝ×ℝ=>∃v:ℝ,∀j,Tendsto (fun n=>wholePlaneJointStep (p j n) (R n) K m y) l (𝓝 v)
  have ae:∀ᵐ y:Fin m→ℝ×ℝ ∂volume,Y y:=by
    filter_upwards [ae_anchoredCoordinates_injective m,null_box_faces T m] with y inj face
    by_cases inside:∀i,‖y i‖<T
    · obtain ⟨v,hv⟩:=tags y inj
      refine ⟨v,fun j=>(hv j).congr' ?_⟩
      have boxes:∀ᶠ r:ℝ in atTop,∀i,‖roundedCoordinates r (y i)‖<T:=
        eventually_all.mpr fun i=>(tendsto_roundedCoordinates (y i)).norm.eventually (Iio_mem_nhds (inside i))
      filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ)),inf.eventually boxes] with n rp b
      rw [wholePlaneJointStep,latticeTupleStep_eq_floor rp,ite_eq_left (fun i=>(grid_site_box rp T _).mpr (b i).le)]
      rfl
    obtain ⟨i,out⟩:=not_forall.mp inside
    have far:T<‖y i‖:=lt_of_le_of_ne (le_of_not_gt out) (face i).symm
    refine ⟨0,fun j=>tendsto_const_nhds.congr' ?_⟩
    filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ)),inf.eventually ((tendsto_roundedCoordinates (y i)).norm.eventually (Ioi_mem_nhds far))] with n rp r
    change T<‖roundedCoordinates (R n) (y i)‖ at r
    rw [wholePlaneJointStep,latticeTupleStep_eq_floor rp,ite_eq_right (fun win=>r.not_ge ((grid_site_box rp T _).mp (win i)))]
  let f:(Fin m→ℝ×ℝ)→ℝ:=fun y=>if h:Y y then h.choose else 0
  refine ⟨∫y,f y,fun j=>?_⟩
  have ev:∀ᵐ y:Fin m→ℝ×ℝ ∂volume,Tendsto (fun n=>wholePlaneJointStep (p j n) (R n) K m y) l (𝓝 (f y)):=
    ae.mono fun y h=>by simpa only [f,dite_eq_left h] using h.choose_spec j
  have dom:∀ᶠ n in l,∀ᵐ y:Fin m→ℝ×ℝ ∂volume,‖wholePlaneJointStep (p j n) (R n) K m y‖≤continuumNeighborMajorant B (wholePlaneMajorantConst A) y:=by
    filter_upwards [inf.eventually (eventually_ge_atTop (1:ℝ)),arms j] with n big arm
    filter_upwards [ae_anchoredCoordinates_injective m] with y inj
    have nn:0≤wholePlaneJointStep (p j n) (R n) K m y:=latticeTupleStep_nonneg _ _ _ _
      (fun x=>mul_nonneg (Real.rpow_nonneg (by linarith:0≤R n) _) measureReal_nonneg) y
    rw [Real.norm_of_nonneg nn]
    exact wholePlaneJointStep_le_majorant (p j n) big mp (Nat.le_ceil _) A0 arm inj
  have step:∀ᶠ n in l,AEStronglyMeasurable (wholePlaneJointStep (p j n) (R n) K m) volume:=
    Eventually.of_forall fun _=>(measurable_latticeTupleStep ..).aestronglyMeasurable
  refine (tendsto_integral_filter_of_dominated_convergence _ step dom (integrable_continuumNeighborMajorant ..) ev).congr' ?_
  filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
  exact whole_plane_integral_equals_moment rp K (p j n) mp

#print axioms common_signed_clipped_moment
end KiwiLean.R404.Triangular.RecordCross
