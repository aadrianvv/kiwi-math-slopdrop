import KiwiLean.R404.Dec23GPSCircleLocal
import KiwiLean.R404.TriangularReservoirArmMoments

/-! A site anywhere in the inner quarter of an annulus which contributes
to its original GPS area must have an open arm of length at least half the
annulus radius. This is pathwise for the original closed hexagons; hence
it yields a uniform first-moment upper bound, without rotational covariance
or a hypothesis about limiting area at a chosen centre. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal NNReal Topology BigOperators Classical

private theorem gate_measurable (o : ℂ) (b : ℝ) (z : Site) :
    MeasurableSet {w : Config | occupiedCircleGate o b w z} := by
  let T := {s : Site | ∃ u∈tile s, dist u o=b}
  have eqs : {w : Config | occupiedCircleGate o b w z} =
      ⋃ y : T, {w : Config | Walk (openSites w) z y.val} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,occupiedCircleGate]
    exact ⟨fun ⟨s,W,k⟩ => ⟨⟨s,k⟩,W⟩,fun ⟨s,W⟩ => ⟨s.val,W,s.property⟩⟩
  rw [eqs]
  exact MeasurableSet.iUnion (fun y => measurableSet_walk
    (fun x => (measurableSet_singleton true).preimage (measurable_pi_apply x)) z y.val)

theorem inner_circle_forces_arm {o : ℂ} {B : ℝ} (large : 4 ≤ B) {z : Site}
    (inner : dist (center z) o ≤ B/4) (p : Icc (0:ℝ) 1) (v : ArmLabels)
    (gate : occupiedCircleGate o B (shortcutThresholdConfig p v) z) :
    v ∈ siteArmFlag p (B/2) z := by
  obtain ⟨y,path,w,wt,hit⟩ := gate
  apply flag_of_path_to_distance path
  rw [←center_dist]
  have d := dist_triangle w (center y) o
  have u := dist_triangle (center y) (center z) o
  rw [dist_comm (center y) (center z)] at u
  linarith only [d,u,inner,hit,tile_bound wt,large]

theorem inner_circle_site_probability {o : ℂ} {B : ℝ} (large : 4 ≤ B) {z : Site}
    (inner : dist (center z) o ≤ B/4) :
    shortcutUniformProduct.real {v | occupiedCircleGate o B (shortcutThresholdConfig critical v) z}
      ≤ diskProb (B/2) := by
  rw [←criticalArmProb_eq,←siteArmFlag_marginal critical (B/2) z]
  exact measureReal_mono (fun v hv => inner_circle_forces_arm large inner critical v hv)

def microscopicGPSRead (o : ℂ) (B : ℝ) (W : Finset Site) (φ : Site → ℝ)
    (v : ArmLabels) : ℝ := ∑ z∈W, {u | occupiedCircleGate o B (shortcutThresholdConfig critical u) z}.indicator
        (fun _ => φ z) v

theorem microscopicGPSRead_integrable (o : ℂ) (B : ℝ) (W : Finset Site) (φ : Site → ℝ) :
    Integrable (microscopicGPSRead o B W φ) shortcutUniformProduct := by
  exact integrable_finsetSum W (fun z _ => (integrable_const _).indicator
    ((gate_measurable o B z).preimage (measurePreserving_shortcutThresholdConfig critical).measurable))

theorem original_gps_first_moment {o : ℂ} {B : ℝ} (large : 4 ≤ B) (W : Finset Site)
    (inner : ∀ z ∈ W, dist (center z) o ≤ B/4) (φ : Site → ℝ) (nn : ∀ z ∈ W, 0 ≤ φ z) :
    (∫ v, microscopicGPSRead o B W φ v ∂shortcutUniformProduct)
      ≤ (diskProb (B/2)) * ∑ z∈W, φ z := by
  unfold microscopicGPSRead
  let E (z : Site) := {u : ArmLabels | occupiedCircleGate o B (shortcutThresholdConfig critical u) z}
  have mm (z : Site) : MeasurableSet (E z) :=
    (gate_measurable o B z).preimage (measurePreserving_shortcutThresholdConfig critical).measurable
  have int (z : Site) : Integrable ((E z).indicator (fun _ : ArmLabels => φ z)) shortcutUniformProduct :=
    (integrable_const _).indicator (mm z)
  change (∫v, ∑ z∈W, (E z).indicator (fun _ => φ z) v ∂shortcutUniformProduct) ≤ _
  rw [integral_finsetSum W (fun z _ => int z),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z zw
  rw [integral_indicator (mm z),setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (inner_circle_site_probability large (inner z zw)) (nn z zw)

#print axioms inner_circle_site_probability
#print axioms original_gps_first_moment
end KiwiLean.R404.Triangular.RecordCross
end
