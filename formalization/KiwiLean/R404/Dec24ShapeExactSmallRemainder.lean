import KiwiLean.R404.Dec24ShapeShortShellRemainder
import KiwiLean.R404.Dec24ShapeVolumeTestMoments
import KiwiLean.R404.Dec24ShapeActualRadiusDifferences

/-! Uniform small-radius error for actual weighted exact atoms. The cost
is governed by the unweighted scalar short shells, because on V=n every
bounded-test evaluation product is deterministically O((n/R^d)^m). -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology BigOperators

def markedAtom {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) (R : ℝ) (n : ℕ) : ℝ :=
  ∫ ω in {ω:Config|clusterVolume ω=(n:ℕ∞)}, shapeTestProd φ (exactShapeEmpirical R ω) ∂siteLaw p

def markedRadiusAtom {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) (R : ℝ) (J n : ℕ) : ℝ :=
  ∫ ω in {ω:Config|clusterVolume ω=(n:ℕ∞)} ∩ {ω | (J:ℝ≥0∞)≤clusterRadius ω},
    shapeTestProd φ (exactShapeEmpirical R ω) ∂siteLaw p

theorem marked_atom_small_radius {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    {B : ℝ} (bp : 0 ≤ B) (hφ : ∀ μ, shapeTestProd φ μ ≤ B*(μ.mass:ℝ)^m)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0<R) (J n : ℕ) {U : ℝ} (up : 0≤U) (ub : (n:ℝ)/R^volumeExponent ≤ U) :
    |markedAtom φ p R n-markedRadiusAtom φ p R J n| ≤
      B*U^m*|fullVolumeMass p n-lastShellMass p (J:ℝ) n| := by
  let A := {ω:Config|clusterVolume ω=(n:ℕ∞)}
  let E := A∩{ω:Config|(J:ℝ≥0∞)≤clusterRadius ω}
  let g (ω:Config) := shapeTestProd φ (exactShapeEmpirical R ω)
  have am : MeasurableSet A := (measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume
  have em : MeasurableSet E := am.inter (measurableSet_le measurable_const measurable_clusterRadius)
  have es : E ⊆ A := inter_subset_left
  have mu (ω : Config) (hw : ω∈A) : ((exactShapeEmpirical R ω).mass:ℝ)=(n:ℝ)/R^volumeExponent := by
    rw [exactShapeEmpirical_mass hw,NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _),
      NNReal.coe_natCast,Real.rpow_neg rp.le,div_eq_inv_mul]
  have bd (ω : Config) (hw : ω∈A) : ‖g ω‖ ≤ B*U^m := by
    dsimp only [g]; rw [Real.norm_eq_abs,abs_of_nonneg (shapeTestProd_nonneg _ _)]
    have b := hφ (exactShapeEmpirical R ω)
    rw [mu ω hw] at b
    exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ub m) bp)
  have gi : IntegrableOn g A (siteLaw p) :=
    Integrable.of_bound (shapeTestProd_measurable_actual φ R).aestronglyMeasurable (B*U^m)
      ((ae_restrict_mem (μ:=siteLaw p) am).mono bd)
  have lm : (siteLaw p).real E=lastShellMass p (J:ℝ) n := by rw [lastShell_eq_exactRadiusMass]; rfl
  change |(∫ ω in A, g ω ∂siteLaw p) -(∫ ω in E, g ω ∂siteLaw p)| ≤ _
  rw [←setIntegral_sdiff em gi es]
  have raw := norm_setIntegral_le_of_norm_le_const (μ:=siteLaw p) (s:=A\E) (f:=g)
    (C:=B*U^m) (by finiteness) (fun ω hw => bd ω hw.1)
  rw [Real.norm_eq_abs,measureReal_sdiff es em, lm] at raw
  apply raw.trans
  change (B*U^m)*(fullVolumeMass p n-lastShellMass p (J:ℝ) n) ≤ _
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg bp (pow_nonneg up _))

#print axioms marked_atom_small_radius
end KiwiLean.R404.Triangular
end
