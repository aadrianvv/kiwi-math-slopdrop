import KiwiLean.R404.Dec24ShapeExactSmallRemainder
import KiwiLean.R404.Dec24ShapeWeightedAtoms

/-! A true compact-volume test of the marked measure equals the finite
sum of its exact mass fibers. No boundedness of the mark outside the
volume support and no finite-measure claim for the infinite cluster
are required. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators

theorem marked_tent_sum {m : ℕ} (φ : Fin m→(ℝ×ℝ)→ᵇℝ≥0)
    (p : Set.Icc (0:ℝ) 1) {R:ℝ} (rp : 0<R) (f : ℝ→ᵇℝ) {U:ℝ}
    (up : 0≤U) (uc : ∀v>U,f v=0) :
    (∫ω in (finiteShell (Set.univ : Set Config) clusterVolume), shapeTestProd φ (exactShapeEmpirical R ω)*f (scaledClusterVolume R ω) ∂siteLaw p) =
      ∑n∈Finset.range (⌊U*R^volumeExponent⌋₊+1), markedAtom φ p R n*f ((n:ℝ)/R^volumeExponent) := by
  let g (ω:Config) := shapeTestProd φ (exactShapeEmpirical R ω)
  let F (ω:Config) := g ω * f (scaledClusterVolume R ω)
  obtain ⟨B,hB,bnd⟩:=shapeTestProd_control φ
  have int : IntegrableOn F (finiteShell (Set.univ : Set Config) clusterVolume) (siteLaw p) := by
    refine Integrable.of_bound ((shapeTestProd_measurable_actual φ R).mul
      (f.continuous.measurable.comp (measurable_scaledClusterVolume R))).aestronglyMeasurable
      (B*U^m*‖f‖) ?_
    filter_upwards [ae_restrict_mem (μ:=siteLaw p) (finiteShell_measurable MeasurableSet.univ measurable_clusterVolume)] with ω hw
    have e := bnd (exactShapeEmpirical R ω)
    rw [empirical_mass_eq_scaled rp (Set.encard_ne_top_iff.mp hw.2)] at e
    dsimp only [F,g]
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (shapeTestProd_nonneg ..)]
    by_cases h : scaledClusterVolume R ω≤U
    · exact mul_le_mul (e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scaledClusterVolume_nonneg rp.le _) h m) hB))
        (f.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg hB (pow_nonneg up _))
    · rw [uc _ (lt_of_not_ge h),norm_zero,mul_zero]
      exact mul_nonneg (mul_nonneg hB (pow_nonneg up _)) (norm_nonneg _)
  have hi : IntegrableOn (fun ω=> g ω*f (((clusterVolume ω).toNat:ℝ)/R^volumeExponent))
      (finiteShell Set.univ clusterVolume) (siteLaw p) := int
  have ht := hasSum_fiber_weight (μ:=siteLaw p) MeasurableSet.univ measurable_clusterVolume
    g (fun n=>f ((n:ℝ)/R^volumeExponent)) hi
  change (∫ω in (finiteShell (Set.univ : Set Config) clusterVolume),g ω*f (((clusterVolume ω).toNat:ℝ)/R^volumeExponent) ∂siteLaw p)=_
  rw [←ht.tsum_eq]
  simp only [shellFiber,Set.univ_inter]
  change (∑'n, markedAtom φ p R n*f ((n:ℝ)/R^volumeExponent))=_
  apply tsum_eq_sum
  intro n hn
  have ha : ⌊U*R^volumeExponent⌋₊<n := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hn
  have hb:= (Nat.floor_lt (mul_nonneg up (Real.rpow_nonneg rp.le _))).mp ha
  rw [uc _ ((lt_div_iff₀ (Real.rpow_pos_of_pos rp _)).mpr hb),mul_zero]

#print axioms marked_tent_sum
end KiwiLean.R404.Triangular
end
