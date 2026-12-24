import KiwiLean.R404.Dec24ShapeCutoffEmpirical

/-! The cutoff multipoint density, with its Euclidean normalization, is the
mixed moment of the actual random cluster-area measure, not just of a
companion lattice discretization. Its common limit is joint over the bias
paths and every nonnegative bounded continuous spatial test. -/
noncomputable section
open Set Filter MeasureTheory Function Finset
open scoped ENNReal NNReal Classical Real BigOperators Topology BoundedContinuousFunction
namespace KiwiLean.R404.Triangular

theorem marked_cell_scale {R : ℝ} (rp : 0 < R) (m : ℕ) :
    (R⁻¹)^(2*m)*R^(armExponent*((m+1 : ℕ):ℝ)) =
      R^armExponent*(R^(-volumeExponent))^m := by
  rw [inv_pow,← Real.rpow_natCast R (2*m),← Real.rpow_neg rp.le,
    ← Real.rpow_natCast (R^(-volumeExponent)) m, ← Real.rpow_mul rp.le,
    ← Real.rpow_add rp,← Real.rpow_add rp]
  congr 1
  push_cast
  unfold armExponent volumeExponent
  ring

theorem empirical_product_integral_eq_cells (p : Set.Icc (0:ℝ) 1) {R : ℝ}
    (rp : 0 < R) (K : ℝ) {m : ℕ} (hm : 0 < m) (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) :
    R^armExponent * (∫ ω in euclideanNoArm R K,
      (∏ i, ((exactShapeEmpirical R ω).testAgainstNN (φ i) : ℝ)) ∂siteLaw p) =
      (R⁻¹)^(2*m) * ∑ x : Fin m → latticeBox (euclideanCutoffBoxScale K*R),
        shapeSpatialProduct φ (fun i => R⁻¹ • latticeCoordinates (x i).val) *
          scaledCutoffMass p R K (Fin.cons 0 (fun i => (x i).val)) := by
  let L := euclideanCutoffBoxScale K*R
  let T (x : Fin m → latticeBox L) := jointOrigin (fun i => (x i).val)
  let W (x : Fin m → latticeBox L) := shapeSpatialProduct φ (fun i => R⁻¹ • latticeCoordinates (x i).val)
  let E := euclideanNoArm R K
  let G (x : Fin m → latticeBox L) (ω : Config) := (T x).indicator (fun _ => W x) ω
  have int (x : Fin m → latticeBox L) : IntegrableOn (G x) E (siteLaw p) :=
    ((integrable_const (W x)).indicator (measurableSet_jointOrigin _)).integrableOn
  have ev (x : Fin m → latticeBox L) :
      ∫ ω in E, G x ω ∂siteLaw p = W x * (siteLaw p).real (euclideanJointCutoff R K (Fin.cons 0 (fun i => (x i).val))) := by
    change (∫ ω in E, (T x).indicator (fun _ => W x) ω ∂siteLaw p) = _
    rw [setIntegral_indicator (measurableSet_jointOrigin _),setIntegral_const,
      euclideanJointCutoff,jointOrigin_cons_zero_eq hm]
    change (siteLaw p).real (E ∩ T x) * W x = W x * (siteLaw p).real (T x ∩ E)
    rw [Set.inter_comm,mul_comm]
  have hI : (∫ ω in E, ∏ i, ((exactShapeEmpirical R ω).testAgainstNN (φ i) : ℝ) ∂siteLaw p) =
      (R^(-volumeExponent))^m * ∑ x, W x * (siteLaw p).real
          (euclideanJointCutoff R K (Fin.cons 0 (fun i => (x i).val))) := by
    calc
      _ = ∫ ω in E, (R^(-volumeExponent))^m * ∑ x, G x ω ∂siteLaw p :=
        setIntegral_congr_fun (measurableSet_euclideanNoArm _ _) (fun _ h => noArm_empirical_product_eq rp K φ h)
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun x _ => int x)]; simp_rw [ev]
  change R^armExponent * (∫ ω in E, _ ∂siteLaw p) = (R⁻¹)^(2*m) * ∑ x, W x * _
  rw [hI]
  simp only [scaledCutoffMass,Fintype.card_fin]
  simp_rw [mul_left_comm (W _),← Finset.mul_sum]
  rw [←mul_assoc,←mul_assoc,marked_cell_scale rp]

theorem goodCutoff_actual_empirical_moments {σ : Type*} [Nonempty σ] {lam K : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (good : GoodSpatialCutoff P K)
    {m : ℕ} (hm : 0 < m) :
    ∃ f : (Fin m → ℝ×ℝ) → ℝ, ∀ (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (j : σ),
      Tendsto (fun R : ℝ => R^armExponent * (∫ ω in euclideanNoArm R K,
        ∏ i, ((exactShapeEmpirical R ω).testAgainstNN (φ i) : ℝ) ∂siteLaw ((P j).p R)))
          atTop (𝓝 (∫ y, shapeSpatialProduct φ y * f y)) := by
  obtain ⟨f,h⟩ := goodCutoff_all_spatial_tests P good hm
  refine ⟨f,fun φ j => (h (shapeSpatialProduct φ) j).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  exact (empirical_product_integral_eq_cells ((P j).p R) rp K hm φ).symm

#print axioms empirical_product_integral_eq_cells
#print axioms goodCutoff_actual_empirical_moments
end KiwiLean.R404.Triangular
