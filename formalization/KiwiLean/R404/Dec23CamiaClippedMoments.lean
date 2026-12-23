import KiwiLean.R404.Dec23CamiaWholePlane
import KiwiLean.R404.Dec23CamiaJointMajorant
import KiwiLean.R404.Dec23CriticalMaxArm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! R404 VOLUME (2)–(3) with the actual connectivity in the whole plane.
No boundary wiring or radius exclusion is smuggled into Camia's connection
probability. The microscopic lattice sites are tested with all repetitions;
critical pointwise limits and an explicit integrable graph bound handle them. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function Finset KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def clippedSiteVolume (R K:ℝ) (ω:Config):ℝ:=truncatedVolume (euclideanCutoffBoxScale K*R) ω/R^volumeExponent

theorem whole_plane_integral_equals_moment {R:ℝ} (rp:0<R) (K:ℝ) (p:Icc (0:ℝ) 1) {m:ℕ} (mp:0<m):
    (∫y,wholePlaneJointStep p R K m y)=R^armExponent*∫ω,clippedSiteVolume R K ω^m ∂siteLaw p:=by
  exact integral_volumeSpatialDensity_eq rp p (euclideanCutoffBoxScale K) mp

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

theorem camia_critical_clipped_moment {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)) (raw:CamiaWholePlaneMultipoints)
    (K:ℝ) {m:ℕ} (mp:0<m):
    ∃v:ℝ,Tendsto (fun R:ℝ=>R^armExponent*∫ω,clippedSiteVolume R K ω^m ∂siteLaw critical) atTop (𝓝 v):=by
  let T:=euclideanCutoffBoxScale K
  let B:=⌈T+1⌉₊
  have ineq:euclideanCutoffBoxScale K+1≤(B:ℝ):=Nat.le_ceil _
  obtain ⟨U,_,up,_,arm⟩:=critical_box_arms_from_disk_limit hc lim
  let ys:=fun y:Fin m→ℝ×ℝ=>∃v:ℝ,Tendsto (fun R:ℝ=>wholePlaneJointStep critical R K m y) atTop (𝓝 v)
  have ae:∀ᵐ y:Fin m→ℝ×ℝ ∂volume,ys y:=by
    filter_upwards [ae_anchoredCoordinates_injective m,null_box_faces T m] with y inj face
    by_cases inside:∀i,‖y i‖<T
    · obtain ⟨a,A⟩:=camia_point_power hc lim raw mp y inj
      refine ⟨a,A.congr' ?_⟩
      have boxes:∀ᶠ R:ℝ in atTop,∀i,‖roundedCoordinates R (y i)‖<T:=eventually_all.mpr fun i=>(tendsto_roundedCoordinates (y i)).norm.eventually (Iio_mem_nhds (inside i))
      filter_upwards [eventually_gt_atTop (0:ℝ),boxes] with R rp b
      rw [wholePlaneJointStep,latticeTupleStep_eq_floor rp,ite_eq_left (fun i=>(grid_site_box rp T _).mpr (b i).le)]
      rfl
    · obtain ⟨i,out⟩:=not_forall.mp inside
      have far:T<‖y i‖:=lt_of_le_of_ne (le_of_not_gt out) (face i).symm
      refine ⟨0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_roundedCoordinates (y i)).norm.eventually (Ioi_mem_nhds far)] with R rp r
      change T<‖roundedCoordinates R (y i)‖ at r
      rw [wholePlaneJointStep,latticeTupleStep_eq_floor rp,ite_eq_right (fun win=>r.not_ge ((grid_site_box rp T _).mp (win i)))]
  let f: (Fin m→ℝ×ℝ)→ℝ := fun y=>if h:ys y then h.choose else 0
  have ev:∀ᵐ y:Fin m→ℝ×ℝ ∂volume,Tendsto (fun R:ℝ=>wholePlaneJointStep critical R K m y) atTop (𝓝 (f y)):=
    ae.mono fun y h=>by simpa only [f,dite_eq_left h] using h.choose_spec
  have dom:∀ᶠ R:ℝ in atTop,∀ᵐ y:Fin m→ℝ×ℝ ∂volume,‖wholePlaneJointStep critical R K m y‖≤continuumNeighborMajorant B (wholePlaneMajorantConst U) y:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R R1
    filter_upwards [ae_anchoredCoordinates_injective m] with y iy
    have nn:0≤wholePlaneJointStep critical R K m y:=by
      apply latticeTupleStep_nonneg
      intro x
      exact mul_nonneg (Real.rpow_nonneg (by linarith:0≤R) _) measureReal_nonneg
    rw [Real.norm_eq_abs,abs_of_nonneg nn]
    exact wholePlaneJointStep_le_majorant critical R1 mp ineq up.le (fun n h _=>(arm n h).2) iy
  have step:∀ᶠ R:ℝ in atTop,AEStronglyMeasurable (wholePlaneJointStep critical R K m) volume:=
    Eventually.of_forall fun _=>(measurable_latticeTupleStep ..).aestronglyMeasurable
  refine ⟨∫y,f y,(tendsto_integral_filter_of_dominated_convergence _ step dom (integrable_continuumNeighborMajorant ..) ev).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  exact whole_plane_integral_equals_moment rp K critical mp

#print axioms whole_plane_integral_equals_moment
#print axioms camia_critical_clipped_moment
end KiwiLean.R404.Triangular.RecordCross
end
