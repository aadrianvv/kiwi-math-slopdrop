import KiwiLean.R404.TriangularFullVagueLimit
import KiwiLean.R404.TriangularDyadicDecomposition

/-! # Exact atom tests for the finite cluster-volume law -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology BoundedContinuousFunction

namespace KiwiLean.R404.Triangular

def finiteClusterAtomTest (p : Set.Icc (0:ℝ) 1) (R : ℝ) (f : ℝ →ᵇ ℝ) : ℝ :=
  ∑' k : ℕ, (R^armExponent * fullVolumeMass p k) * f ((k:ℝ)/R^volumeExponent)

theorem finiteClusterAtomTest_eq_integral (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 < R) (f : ℝ →ᵇ ℝ) :
    finiteClusterAtomTest p R f = ∫ v, f v ∂finiteClusterVolumeMeasure p R := by
  let g (ω : Config) := f (scaledClusterVolume R ω)
  have hgMeas : Measurable g := f.continuous.measurable.comp (measurable_scaledClusterVolume R)
  have hg : Integrable g (siteLaw p) :=
    (integrable_const ‖f‖).mono' hgMeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (scaledClusterVolume R ω))
  rw [finiteClusterVolumeMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),smul_eq_mul,
    integral_map (measurable_scaledClusterVolume R).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  have hs : finiteShell (Set.univ : Set Config) clusterVolume = finiteClusterEvent := by
    simp [finiteShell,finiteClusterEvent]
  have hi : IntegrableOn (fun ω => f (((clusterVolume ω).toNat:ℝ)/R^volumeExponent))
      (finiteShell Set.univ clusterVolume) (siteLaw p) := hs.symm ▸ hg.integrableOn
  have H := hasSum_measuredShellIntegral (μ := siteLaw p)
    (f := fun k : ℕ => f ((k:ℝ)/R^volumeExponent)) MeasurableSet.univ measurable_clusterVolume hi
  rw [hs] at H
  have H' := H.mul_left (R^armExponent)
  unfold finiteClusterAtomTest
  refine HasSum.tsum_eq (H'.congr_fun ?_)
  intro k
  unfold measuredShellMass shellFiber fullVolumeMass
  simp only [Set.univ_inter,smul_eq_mul]
  ring

theorem finiteClusterAtomTest_eq_finite (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (f : ℝ →ᵇ ℝ) (I : Finset ℕ)
    (hzero : ∀ k ∉ I, f ((k:ℝ)/R^volumeExponent) = 0) :
    finiteClusterAtomTest p R f =
      ∑ k ∈ I, (R^armExponent * fullVolumeMass p k) * f ((k:ℝ)/R^volumeExponent) := by
  unfold finiteClusterAtomTest
  exact tsum_eq_sum fun k hk => by rw [hzero k hk,mul_zero]

theorem finiteClusterAtomTest_common_limit {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {B : ℝ} (htail : SpatialFiniteTailBound P B)
    (hgood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K)
    (f : ℝ →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x ≤ δ, f x = 0) :
    ∃ ℓ : ℝ, ∀ j,
      Tendsto (fun R : ℝ => finiteClusterAtomTest ((P j).p R) R f) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ,hℓ⟩ := finiteClusterVolume_test_common_limit P htail hgood f hδ hf
  refine ⟨ℓ,fun j => (hℓ j).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (finiteClusterAtomTest_eq_integral ((P j).p R) hR f).symm

#print axioms finiteClusterAtomTest_eq_integral
#print axioms finiteClusterAtomTest_common_limit

end KiwiLean.R404.Triangular
