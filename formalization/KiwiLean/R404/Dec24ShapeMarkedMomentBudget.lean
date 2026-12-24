import KiwiLean.R404.Dec24ShapeFactorialShift
import KiwiLean.R404.Dec24ShapeMarkedVolumeLaw
import KiwiLean.R404.TriangularCutoffMomentBudget

/-! K1613, §3: the true marked cutoff mass measures, weighted by one power
of mass, converge weakly along all microscopic bias paths to a common measure.
The factorial budget is proved from the original unmarked volume estimate (7). -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

theorem marked_moment_le_volume {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    {B : ℝ} (_bp : 0 ≤ B) (hφ : ∀ μ, shapeTestProd φ μ ≤ B*(μ.mass:ℝ)^m)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R) (K : ℝ) (k : ℕ) :
    (∫ v, v^k ∂(cutoffMarkedFiniteMeasure φ p R K : Measure ℝ)) ≤
      B*euclideanCutoffMoment p R K (m+(k+1)) := by
  rw [integral_cutoffMarkedFinite_pow φ p rp K k]
  let S := euclideanNoArm R K
  let v := scaledClusterVolume R
  let N := m+(k+1)
  have vs : Measurable v := measurable_scaledClusterVolume R
  let D := volumeCutoffMax R K
  have int : IntegrableOn (fun ω => (v ω)^N) S (siteLaw p) := by
    apply (integrable_const (D^N)).mono' (vs.pow_const N).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=siteLaw p) (measurableSet_euclideanNoArm R K)] with ω hw
    have vn := scaledClusterVolume_nonneg rp.le ω
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg vn _)]
    exact pow_le_pow_left₀ vn (noArm_scaled_le rp hw) N
  have mono := setIntegral_mono_on (integrable_cutoff_marked_pow p rp K φ (k+1))
    (int.const_mul B) (measurableSet_euclideanNoArm R K) (fun ω hw => by
      have h := hφ (exactShapeEmpirical R ω)
      rw [empirical_mass_eq_scaled rp (originCluster_finite_on_euclideanNoArm rp.le hw)] at h
      change shapeTestProd φ (exactShapeEmpirical R ω)*(v ω)^(k+1) ≤ B*(v ω)^(m+(k+1))
      rw [pow_add (v ω) m (k+1), ←mul_assoc B ((v ω)^m) ((v ω)^(k+1))]
      exact mul_le_mul_of_nonneg_right h (pow_nonneg (scaledClusterVolume_nonneg rp.le _) _))
  rw [integral_const_mul] at mono
  change _ ≤ B*(R^armExponent*(∫ ω in S, (v ω)^N ∂siteLaw p))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left mono (Real.rpow_nonneg rp.le _)

theorem goodCutoff_marked_mass_budget {σ : Type*} [Nonempty σ] {lam K : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (good : GoodSpatialCutoff P K)
    {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) :
    ∃ C>0, ∀ j, ∀ᶠ R:ℝ in atTop, FactorialMomentBudget
      (cutoffMarkedFiniteMeasure φ ((P j).p R) R K : Measure ℝ) C := by
  obtain ⟨B,hB,bnd⟩ := shapeTestProd_control φ
  obtain ⟨A,hA,hArm,_⟩ := good
  obtain ⟨C,c,cc⟩ := Shape.shifted_factorial_budget m hB (cutoffMomentConstant_pos K A)
  refine ⟨C,c,?_⟩
  intro j
  filter_upwards [eventually_ge_atTop (1:ℝ),hArm j] with R hr ha
  have rp : 0<R := zero_lt_one.trans_le hr
  let p := (P j).p R
  have support := ae_cutoffMarkedFinite_support φ p rp K
  refine ⟨support.mono (fun _ x => x.1),fun k => ?_,fun k => ?_⟩
  · apply (integrable_const (volumeCutoffMax R K ^ k)).mono' (by fun_prop)
    filter_upwards [support] with v hv
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hv.1 _)]
    exact pow_le_pow_left₀ hv.1 hv.2 k
  · have h1 := marked_moment_le_volume φ hB bnd p rp K k
    have h2 := euclideanCutoffMoment_le_eq7 p hr (m:=m+(k+1)) (by omega) hA ha
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hB).trans (cc k))

#print axioms goodCutoff_marked_mass_budget
end KiwiLean.R404.Triangular
end
