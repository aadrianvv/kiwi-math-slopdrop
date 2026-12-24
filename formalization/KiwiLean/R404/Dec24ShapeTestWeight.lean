import KiwiLean.R404.Dec24ShapeExactSmallRemainder
import KiwiLean.R404.Dec24ShapeWeightedAtoms
import KiwiLean.R404.Dec24ShapeMarkedEnergyBudget

/-! Compact spatial test products admit one scale-independent axial support
box. Their actual radius-restricted atom is the finite weighted array to
which the marked Fourier argument applies. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric Finset
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology BigOperators

theorem shape_spatial_support {m : ℕ} (φ : Fin m→(ℝ×ℝ)→ᵇℝ≥0) (comp : ∀ i, HasCompactSupport (φ i)) :
    ∃ K≥1, ∀ {R:ℝ}, 0<R → ∀ i z, z∉shapeSiteBox R K → φ i (RecordCross.areaPoint R z)=0 := by
  obtain ⟨K,hK,cover⟩ := (isCompact_iUnion comp).isBounded.subset_closedBall_lt (1:ℝ) (0:ℝ×ℝ)
  refine ⟨K,hK.le,?_⟩
  intro R rp i z h
  by_contra x
  have sm : RecordCross.areaPoint R z ∈ tsupport (φ i) :=
    subset_tsupport (φ i) x
  have hh := Metric.mem_closedBall.mp (cover (Set.mem_iUnion_of_mem i sm))
  have z0 : RecordCross.areaPoint R 0=0 := by rw [RecordCross.areaPoint_coordinates]; simp
  rw [← z0,dist_comm (RecordCross.areaPoint R z),RecordCross.areaPoint_dist rp] at hh
  apply h
  change z∈(finite_latticeBox (K*R)).toFinset
  apply (finite_latticeBox (K*R)).mem_toFinset.mpr
  change (siteRadius z:ℝ) ≤ K*R
  simpa only [latticeDist,sub_zero] using (div_le_iff₀ rp).mp hh

def shapeWeight {m:ℕ} (φ : Fin m → (ℝ×ℝ)→ᵇℝ≥0) (R:ℝ) (x : Fin m→Site) : ℝ :=
  (∏ i,(φ i (RecordCross.areaPoint R (x i)):ℝ))/(R^volumeExponent)^m

theorem shapeWeight_bound {m:ℕ} (φ : Fin m → (ℝ×ℝ)→ᵇℝ≥0) {R:ℝ} (rp : 0<R) (x : Fin m→Site) :
    ‖(shapeWeight φ R x:ℂ)‖ ≤ ‖shapeSpatialProduct φ‖/(R^volumeExponent)^m := by
  rw [Complex.norm_real,Real.norm_eq_abs,shapeWeight,abs_div,abs_of_pos (pow_pos (Real.rpow_pos_of_pos rp _) _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change |∏ i,(φ i (RecordCross.areaPoint R (x i)):ℝ)| ≤ _
  simpa only [Real.norm_eq_abs,shapeSpatialProduct_apply] using
    (shapeSpatialProduct φ).norm_coe_le_norm (fun i => RecordCross.areaPoint R (x i))

theorem shapePoly_testWeight_eq {m:ℕ} (φ : Fin m → (ℝ×ℝ)→ᵇℝ≥0) {R K:ℝ} (rp : 0<R)
    (support : ∀i z,z∉shapeSiteBox R K→φ i (RecordCross.areaPoint R z)=0)
    {ω : Config} (finite : (originCluster ω).Finite) :
    shapePoly (shapeTupleBox m R K) (shapeWeight φ R) ω = shapeTestProd φ (exactShapeEmpirical R ω) := by
  have eq := congrArg NNReal.toReal (exactShape_test_polynomial R φ (shapeSiteBox R K) support finite)
  change _ = ∏ i,((exactShapeEmpirical R ω).testAgainstNN (φ i):ℝ)
  rw [← NNReal.coe_prod]
  rw [eq]
  rw [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _),Real.rpow_neg rp.le,inv_pow]
  unfold shapePoly shapeTupleBox
  rw [NNReal.coe_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ω∈jointOrigin x
  · simp only [indicator_of_mem hx,NNReal.coe_prod,shapeWeight]; ring
  · simp [hx]

theorem markedRadiusAtom_eq_polynomial {m:ℕ} (φ : Fin m → (ℝ×ℝ)→ᵇℝ≥0)
    (p : Set.Icc (0:ℝ) 1) {R K:ℝ} (rp : 0<R)
    (support : ∀i z,z∉shapeSiteBox R K→φ i (RecordCross.areaPoint R z)=0) (J : ℕ) :
    markedRadiusAtom φ p R J = markedPolyAtom p (J:ℝ) (shapeTupleBox m R K) (shapeWeight φ R) := by
  funext n
  let S := shellFiber (terminalShell clusterRadius (J:ℝ)) clusterVolume n
  have events : S = {ω:Config|clusterVolume ω=(n:ℕ∞)} ∩ {ω | (J:ℝ≥0∞)≤clusterRadius ω} := by
    ext ω
    constructor
    · intro h
      exact ⟨h.2,by simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_natCast] using h.1.1⟩
    · intro h
      exact ⟨⟨by simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_natCast] using h.2,
        (finite_radius_iff_finite_volume ω).mpr (h.1.symm ▸ ENat.natCast_ne_top n)⟩,h.1⟩
  change (∫ω in _, _ ∂siteLaw p) = (∫ω in S, _ ∂siteLaw p)
  rw [←events]
  exact setIntegral_congr_fun (shellFiber_measurable (terminalShell_measurable measurable_clusterRadius _) measurable_clusterVolume n)
    (fun ω hw => (shapePoly_testWeight_eq φ rp support
      (Set.encard_ne_top_iff.mp (by change clusterVolume ω≠⊤; rw [show clusterVolume ω=(n:ℕ∞) from hw.2]; simp))).symm)

#print axioms shape_spatial_support
#print axioms markedRadiusAtom_eq_polynomial
end KiwiLean.R404.Triangular
end
