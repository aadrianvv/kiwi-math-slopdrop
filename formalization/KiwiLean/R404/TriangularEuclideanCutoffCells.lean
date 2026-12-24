import KiwiLean.R404.TriangularWeightedTupleCells
import KiwiLean.R404.TriangularMultipointNormalizer
import KiwiLean.R404.TriangularVolumeMomentScale

/-! R404 PROOF §3: the literal cluster-volume moment with the
Euclidean no-arm cutoff is exactly the integral of the anchored,
rounded joint-cutoff density. The ordinary one-arm finite-scale
input then gives the uniform bound (7), with the original exponents.
-/

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

def euclideanCutoffBoxScale (K : ℝ) : ℝ := max 1 (2*K)

def euclideanNoArm (R K : ℝ) : Set Config := {ω | EuclideanArm (K*R) ω}ᶜ

theorem measurableSet_euclideanNoArm (R K : ℝ) : MeasurableSet (euclideanNoArm R K) :=
  (measurableSet_euclideanArm _).compl

theorem originCluster_subset_cutoffBox {R K : ℝ} (hR : 0 ≤ R) {ω : Config}
    (hω : ω ∈ euclideanNoArm R K) :
    originCluster ω ⊆ latticeBox (euclideanCutoffBoxScale K*R) := by
  intro x hx
  have hd : euclideanRadius x < K*R :=
    lt_of_not_ge (fun hx' => hω ⟨x,hx,hx'⟩)
  have he := latticeRadius_le_twice_euclidean x
  have hf := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2*K)) hR
  change (siteRadius x:ℝ) ≤ euclideanCutoffBoxScale K*R
  dsimp only [euclideanCutoffBoxScale]
  linarith only [hd,he,hf]

theorem originCluster_finite_on_euclideanNoArm {R K : ℝ} (hR : 0 ≤ R) {ω : Config}
    (hω : ω ∈ euclideanNoArm R K) : (originCluster ω).Finite :=
  (finite_latticeBox _).subset (originCluster_subset_cutoffBox hR hω)

theorem originVolume_eq_truncated_on_euclideanNoArm {R K : ℝ} (hR : 0 ≤ R) {ω : Config}
    (hω : ω ∈ euclideanNoArm R K) :
    ((originCluster ω).ncard:ℝ) = truncatedVolume (euclideanCutoffBoxScale K*R) ω := by
  rw [truncatedVolume,Set.inter_eq_left.mpr (originCluster_subset_cutoffBox hR hω)]
  rfl

def euclideanCutoffMoment (p : Set.Icc (0 : ℝ) 1) (R K : ℝ) (m : ℕ) : ℝ :=
  R^armExponent * ∫ ω in euclideanNoArm R K,
    (((originCluster ω).ncard:ℝ)/R^volumeExponent)^m ∂siteLaw p

def euclideanCutoffDensity (p : Set.Icc (0 : ℝ) 1) (R K : ℝ) (m : ℕ)
    (y : Fin m → ℝ × ℝ) : ℝ :=
  latticeTupleStep R (euclideanCutoffBoxScale K*R) m
    (fun x => scaledCutoffMass p R K (Fin.cons 0 x)) y

theorem measurable_euclideanCutoffDensity (p : Set.Icc (0 : ℝ) 1) (R K : ℝ) (m : ℕ) :
    Measurable (euclideanCutoffDensity p R K m) := measurable_latticeTupleStep _ _ _ _

theorem integrable_euclideanCutoffDensity (p : Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R) (K : ℝ) (m : ℕ) :
    Integrable (euclideanCutoffDensity p R K m) := integrable_latticeTupleStep hR _ _ _

theorem euclideanCutoffDensity_nonneg (p : Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 ≤ R) (K : ℝ) (m : ℕ) (y : Fin m → ℝ × ℝ) :
    0 ≤ euclideanCutoffDensity p R K m y :=
  latticeTupleStep_nonneg _ _ _ _
    (fun _ => mul_nonneg (Real.rpow_nonneg hR _) measureReal_nonneg) y

/-- In fact the floor formula is valid everywhere: if a rounded site
is outside the enclosing box, its actual joint-cutoff event is empty. -/
theorem euclideanCutoffDensity_eq_floor (p : Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R) (K : ℝ) (m : ℕ) (y : Fin m → ℝ × ℝ) :
    euclideanCutoffDensity p R K m y =
      scaledCutoffMass p R K (Fin.cons 0 (fun i => latticeFloorSite R (y i))) := by
  rw [euclideanCutoffDensity,latticeTupleStep_eq_floor hR]
  split_ifs with h
  · rfl
  · suffices H : euclideanJointCutoff R K (Fin.cons 0 (fun i => latticeFloorSite R (y i))) = ∅ by
      rw [scaledCutoffMass,H,measureReal_empty,mul_zero]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    apply h
    intro i
    exact originCluster_subset_cutoffBox hR.le hω.2 (by simpa using hω.1 i.succ)

private theorem cutoffCell_scale {R : ℝ} (hR : 0 < R) (m : ℕ) :
    R^(armExponent*((m+1 : ℕ):ℝ))*(R⁻¹)^(2*m) =
      R^armExponent/(R^volumeExponent)^m := by
  rw [inv_pow,← Real.rpow_natCast R (2*m),← Real.rpow_natCast (R^volumeExponent) m,
    ← Real.rpow_mul hR.le,div_eq_mul_inv,← Real.rpow_neg hR.le,← Real.rpow_neg hR.le,
    ← Real.rpow_add hR,← Real.rpow_add hR]
  congr 1
  push_cast
  unfold armExponent volumeExponent
  ring

theorem cutoffMoment_eq_truncated (p : Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 ≤ R) (K : ℝ) (m : ℕ) :
    euclideanCutoffMoment p R K m =
      R^armExponent * ∫ ω in euclideanNoArm R K,
        (truncatedVolume (euclideanCutoffBoxScale K*R) ω/R^volumeExponent)^m ∂siteLaw p := by
  unfold euclideanCutoffMoment
  congr 1
  apply setIntegral_congr_fun (measurableSet_euclideanNoArm _ _)
  intro ω hω
  dsimp only
  rw [originVolume_eq_truncated_on_euclideanNoArm hR hω]

theorem integral_euclideanCutoffDensity (p : Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R) (K : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ y, euclideanCutoffDensity p R K m y) = euclideanCutoffMoment p R K m := by
  let L := euclideanCutoffBoxScale K*R
  rw [cutoffMoment_eq_truncated p hR.le]
  unfold euclideanCutoffDensity
  rw [integral_latticeTupleStep_eq hR]
  have hI :
      (∫ ω in euclideanNoArm R K, (truncatedVolume L ω / R^volumeExponent)^m ∂siteLaw p) =
      (∫ ω in euclideanNoArm R K, truncatedVolume L ω ^ m ∂siteLaw p)/(R^volumeExponent)^m := by
    simp_rw [div_pow,div_eq_mul_inv,integral_mul_const]
  change _ = R^armExponent * ∫ ω in euclideanNoArm R K,
    (truncatedVolume L ω/R^volumeExponent)^m ∂siteLaw p
  rw [hI,integral_truncatedVolume_pow_eq_joint_sum]
  have hm' (x : Fin m → latticeBox L) :
      ((siteLaw p).restrict (euclideanNoArm R K)).real (jointOrigin (fun i => (x i).val)) =
        (siteLaw p).real (euclideanJointCutoff R K (Fin.cons 0 (fun i => (x i).val))) := by
    rw [euclideanJointCutoff,jointOrigin_cons_zero_eq hm,measureReal_def,measureReal_def,
      Measure.restrict_apply (measurableSet_jointOrigin _)]
    rfl
  simp_rw [hm',scaledCutoffMass,Fintype.card_fin,← Finset.mul_sum]
  rw [← mul_assoc,mul_comm ((R⁻¹)^(2*m)),cutoffCell_scale hR]
  ring

/-- Exact (7), under the ordinary one-arm bound up to the cutoff
scale (with the stated enclosing-box convention). -/
theorem euclideanCutoffMoment_le_eq7 (p : Set.Icc (0 : ℝ) 1) {R K : ℝ}
    (hR : 1 ≤ R) {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ B*(L:ℝ)^(-armExponent)) :
    euclideanCutoffMoment p R K m ≤
      (latticeVolumeMomentConstant B*(euclideanCutoffBoxScale K)^volumeExponent)^m*(m.factorial:ℝ) := by
  rw [cutoffMoment_eq_truncated p (by linarith only [hR])]
  refine le_trans ?_
    (normalized_truncatedVolume_pow_le_Volume2 hR (le_max_left _ _) hm p hB hArm)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith only [hR]) _)
  refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun ω =>
    pow_nonneg (div_nonneg (truncatedVolume_nonneg _ _) (by positivity)) _)
  simp_rw [div_pow,div_eq_mul_inv]
  exact (integrable_truncatedVolume_pow _ _ (siteLaw p)).mul_const _

#print axioms integral_euclideanCutoffDensity
#print axioms euclideanCutoffMoment_le_eq7

end KiwiLean.R404.Triangular

