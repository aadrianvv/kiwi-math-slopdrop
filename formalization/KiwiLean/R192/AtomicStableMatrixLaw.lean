import KiwiLean.R192.StableMatrixPartitionLaw
import KiwiLean.R192.StableJumpScaling
import KiwiLean.R192.StableAtomicMatrix
import KiwiLean.R192.StableMatrixPositive
import KiwiLean.R192.AtomicGaugeDerivatives
import Mathlib.MeasureTheory.Integral.Pi

/-!
# R192 §§1 and 4: exact law of the finite weighted stable matrix

For each real continuous linear test of the matrix entries, the log
characteristic function of the canonical cloud splits into a finite sum
of intensity integrals. Each term agrees with one independent positive
scalar stable variable, by the exact dilation of the Gamma jump measure.
The test is not restricted to rank-one quadratic forms.

An atom of mass `w` contributes the vector `w^(1/(2*α)) • u`, so the
rank-one scaling is squared before it enters the stable exponent.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

namespace KiwiLean.R192.AtomicStableMatrixLaw

open PositiveStableLaw StableJumpScaling SigmaFinitePoissonLaplace MarkedStableLaplace
  StableMatrixLaplace StableMatrixPartitionLaw FiniteMarkedCharacteristic
  StableCloudCharacteristic StableAtomicMatrix StableMatrixPositive

/-- The signed intensity test for the actual scalar positive stable law. -/
theorem scalar_phase_decrement_integrable {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (c : ℝ) :
    Integrable (fun t => phase (c * mark t) - 1) (jumpMeasure α) := by
  let g (z : ℝ × Unit) := c * mark z.1
  have gm : Measurable g := (measurable_mark.comp measurable_fst).const_mul c
  have h := phase_decrement_integrable (Measure.dirac ()) hα hα₁ (abs_nonneg c) gm
    (fun z => by rw [Real.norm_eq_abs]; simp [g, abs_mul, abs_of_nonneg (mark_nonneg z.1)])
  rw [Measure.prod_dirac] at h
  exact h.comp_measurable measurable_prodMk_right

theorem scalar_stable_characteristic {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (c : ℝ) :
    (∫ x, phase (c * x) ∂stableLaw α) =
      Complex.exp (∫ t, phase (c * mark t) - 1 ∂jumpMeasure α) := by
  have phaseMeas : Measurable (fun x : ℝ => phase (c * x)) :=
    measurable_phase.comp (measurable_id.const_mul c)
  let g (t : ℝ) := c * mark t
  have gm : Measurable g := measurable_mark.const_mul c
  have scale (n : ℕ) (η : Cloud ℝ) : stratumSum g n η = c * stratumSum mark n η := by
    unfold stratumSum FiniteMarkedPoisson.markedSum g
    exact (Finset.mul_sum _ _ _).symm
  have sums : ∀ᵐ η ∂cloudLaw (jumpMeasure α), Summable (fun n => stratumSum g n η) :=
    (summable_jumps_ae hα hα₁).mono (fun η h => by simpa only [scale] using h.mul_left c)
  rw [stableLaw, integral_map measurable_stableSample.aemeasurable phaseMeas.aestronglyMeasurable]
  calc
    _ = ∫ η, phase (∑' n, stratumSum g n η) ∂cloudLaw (jumpMeasure α) := by
      apply integral_congr_ae
      filter_upwards [summable_jumps_ae hα hα₁] with η h
      have nn (n : ℕ) : 0 ≤ stratumSum mark n η := stratumSum_nonneg mark_nonneg n η
      rw [stableSample, ← ENNReal.ofReal_tsum_of_nonneg nn h,
        ENNReal.toReal_ofReal (tsum_nonneg nn)]
      simp only [scale, tsum_mul_left]
    _ = _ := canonical_cloud_characteristic _ gm (scalar_phase_decrement_integrable hα hα₁ c) sums

/-- Dilating the mark multiplies the signed intensity integral by `r^α`. -/
theorem phase_decrement_dilation {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (c : ℝ) :
    (∫ t, phase ((r * c) * mark t) - 1 ∂jumpMeasure α) =
      (r ^ α) • (∫ t, phase (c * mark t) - 1 ∂jumpMeasure α) := by
  rcases hr.eq_or_lt with zero | pos
  · simp [← zero, Real.zero_rpow hα.ne', phase_zero]
  · let f (t : ℝ) := phase (c * mark t) - 1
    have fm : Measurable f := (measurable_phase.comp (measurable_mark.const_mul c)).sub measurable_const
    calc
      _ = ∫ t, f (r * t) ∂jumpMeasure α := by
        apply integral_congr_ae
        refine ae_of_all _ (fun t => ?_)
        have markScale : mark (r * t) = r * mark t := by
          unfold mark
          rw [mul_max_of_nonneg _ _ hr, mul_zero]
        change phase ((r * c) * mark t) - 1 = phase (c * mark (r * t)) - 1
        rw [markScale, mul_left_comm c r, mul_assoc]
      _ = ∫ t, f t ∂(jumpMeasure α).map (fun t => r * t) :=
        (integral_map (measurable_id.const_mul r).aemeasurable fm.aestronglyMeasurable).symm
      _ = _ := by rw [map_jumpMeasure_mul α pos, integral_smul_measure,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hr α)]

/-- A finite atom's mass is absorbed into this scaling of its vector. -/
def atomScale (α : ℝ) (w : ℝ≥0∞) : ℝ := w.toReal ^ (1 / (2 * α))

theorem atomScale_rpow {α : ℝ} (hα : 0 < α) (w : ℝ≥0∞) :
    atomScale α w ^ (2 * α) = w.toReal := by
  have nz : (2 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα.ne'
  rw [atomScale, ← Real.rpow_mul ENNReal.toReal_nonneg, div_mul_cancel₀ 1 nz, Real.rpow_one]

theorem atomScale_sq_rpow {α : ℝ} (hα : 0 < α) (w : ℝ≥0∞) :
    (atomScale α w ^ (2 : ℕ)) ^ α = w.toReal := by
  have nn : 0 ≤ atomScale α w := Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc
    _ = (atomScale α w ^ (2 : ℝ)) ^ α := by rw [Real.rpow_two]
    _ = atomScale α w ^ (2 * α) := (Real.rpow_mul nn 2 α).symm
    _ = _ := atomScale_rpow hα w

variable {J ι : Type*} [Fintype J] [Fintype ι]

private def outer (v : ι → ℝ) (i j : ι) : ℝ := v i * v j

/-- Entry readout of the finite sum with independently sampled scalar
coefficients and the stably scaled vectors. -/
def iidEntries (α : ℝ) (v : J → ι → ℝ) (w : J → ℝ≥0∞) (s : J → ℝ) (i j : ι) : ℝ :=
  ∑ k, s k * ((atomScale α (w k) * v k i) * (atomScale α (w k) * v k j))

omit [Fintype ι] in
theorem measurable_iidEntries (α : ℝ) (v : J → ι → ℝ) (w : J → ℝ≥0∞) :
    Measurable (iidEntries α v w) := by
  exact Measurable.of_eval (fun i => Measurable.of_eval (fun j =>
    Finset.measurable_sum Finset.univ fun k _ => (measurable_pi_apply k).mul_const _))

omit [Fintype ι] in
private theorem iid_linear_test (α : ℝ) (v : J → ι → ℝ) (w : J → ℝ≥0∞) (s : J → ℝ)
    (L : (ι → ι → ℝ) →L[ℝ] ℝ) :
    L (iidEntries α v w s) = ∑ k, (atomScale α (w k) ^ 2 * L (outer (v k))) * s k := by
  have expand : iidEntries α v w s = ∑ k, (atomScale α (w k) ^ 2 * s k) • outer (v k) := by
    funext i j
    simp only [iidEntries, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [expand, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul]
  ring

private theorem iid_charFunDual {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (v : J → ι → ℝ) (w : J → ℝ≥0∞) (L : (ι → ι → ℝ) →L[ℝ] ℝ) :
    charFunDual ((Measure.pi fun _ : J => stableLaw α).map (iidEntries α v w)) L =
      Complex.exp (∑ k, (w k).toReal • (∫ t, phase (L (outer (v k)) * mark t) - 1
        ∂jumpMeasure α)) := by
  rw [charFunDual_apply]
  have read (M : ι → ι → ℝ) : Complex.exp ((L M : ℂ) * Complex.I) = phase (L M) := by
    rw [phase, mul_comm]
  simp_rw [read]
  have pm : Measurable (fun x : ι → ι → ℝ => phase (L x)) :=
    measurable_phase.comp L.continuous.measurable
  rw [integral_map (measurable_iidEntries α v w).aemeasurable pm.aestronglyMeasurable]
  simp_rw [iid_linear_test, phase_finsetSum]
  rw [integral_fintype_prod_eq_prod (fun k x => phase ((atomScale α (w k) ^ 2 * L (outer (v k))) * x))]
  simp_rw [scalar_stable_characteristic hα hα₁,
    phase_decrement_dilation hα (sq_nonneg (atomScale α (w _))),
    atomScale_sq_rpow hα, Complex.exp_sum]

variable {A : Type*} [MeasurableSpace A]

/-- Finite positive atomic direction measure, with all masses displayed. -/
def directionAtoms (atom : J → A) (w : J → ℝ≥0∞) : Measure A :=
  ∑ k, w k • Measure.dirac (atom k)

omit [Fintype ι] in
theorem finite_directionAtoms (atom : J → A) (w : J → ℝ≥0∞) (hw : ∀ k, w k ≠ ∞) :
    IsFiniteMeasure (directionAtoms atom w) := by
  classical
  refine ⟨?_⟩
  simp only [directionAtoms, Measure.finsetSum_apply,
    Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun k _ => lt_top_iff_ne_top.mpr (hw k))

omit [Fintype ι] in
private theorem integral_prod_directionAtoms (m : Measure ℝ) [SFinite m]
    (atom : J → A) (w : J → ℝ≥0∞) (hw : ∀ k, w k ≠ ∞)
    (f : ℝ × A → ℂ) (fm : Measurable f)
    (fi : ∀ k, Integrable (fun t : ℝ => f (t, atom k)) m) :
    (∫ z, f z ∂m.prod (directionAtoms atom w)) =
      ∑ k, (w k).toReal • (∫ t : ℝ, f (t, atom k) ∂m) := by
  classical
  let m' (k : J) : Measure A := w k • Measure.dirac (atom k)
  have one (k : J) : m.prod (m' k) = w k • Measure.map (fun t : ℝ => (t, atom k)) m := by
    change m.prod (w k • Measure.dirac (atom k)) = _
    rw [Measure.prod_smul_right, Measure.prod_dirac]
  have pieces : m.prod (directionAtoms atom w) = ∑ k, m.prod (m' k) := by
    change m.prod (∑ k, m' k) = _
    rw [← Measure.sum_fintype, Measure.prod_sum_right, Measure.sum_fintype]
  rw [pieces, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro k _
    rw [one, integral_smul_measure, integral_map measurable_prodMk_right.aemeasurable
      fm.aestronglyMeasurable]
  · intro k _
    rw [one]
    exact ((integrable_map_measure fm.aestronglyMeasurable
      measurable_prodMk_right.aemeasurable).mpr (fi k)).smul_measure (hw k)

variable [Nonempty A]

/-- All matrix entries have the same joint law in the canonical marked
cloud and in the weighted finite sum of independent scalar stable jumps. -/
theorem canonical_matrixLaw_eq_iid {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (dir : A → ι → ℝ) (dm : ∀ i, Measurable (fun u => dir u i))
    (bound : ∀ u i, |dir u i| ≤ 1)
    (atom : J → A) (w : J → ℝ≥0∞) (hw : ∀ k, w k ≠ ∞) :
    letI := finite_directionAtoms atom w hw
    (markedCloud (directionAtoms atom w) α).map (canonicalEntries dir) =
      (Measure.pi fun _ : J => stableLaw α).map (iidEntries α (dir ∘ atom) w) := by
  let this := finite_directionAtoms atom w hw
  let ν := directionAtoms atom w
  let P := markedCloud ν α
  let Q := Measure.pi (fun _ : J => stableLaw α)
  have : IsFiniteMeasure (P.map (canonicalEntries dir)) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (Q.map (iidEntries α (dir ∘ atom) w)) := Measure.isFiniteMeasure_map _ _
  change P.map (canonicalEntries dir) = Q.map (iidEntries α (dir ∘ atom) w)
  apply Measure.ext_of_charFunDual
  funext L
  rw [canonical_matrix_charFunDual ν hα hα₁ dir dm bound L, iid_charFunDual hα hα₁]
  let f (z : ℝ × A) := phase (L (fun i j => rankOne dir z i j)) - 1
  have rankMeas : Measurable (fun (z : ℝ × A) i j => rankOne dir z i j) :=
    Measurable.of_eval (fun i => Measurable.of_eval (fun j =>
      ((dm i).comp measurable_snd).mul ((dm j).comp measurable_snd) |>.mul
        (measurable_mark.comp measurable_fst)))
  have fm : Measurable f :=
    (measurable_phase.comp (L.continuous.measurable.comp rankMeas)).sub measurable_const
  have atomTest (k : J) (t : ℝ) : f (t, atom k) =
      phase (L (outer (dir (atom k))) * mark t) - 1 := by
    have entries : (fun i j => rankOne dir (t, atom k) i j) =
        mark t • outer (dir (atom k)) := by
      funext i j
      simp [rankOne, outer, mul_comm]
    simp only [f, entries, map_smul, smul_eq_mul, mul_comm (mark t)]
  change Complex.exp (∫ z, f z ∂(jumpMeasure α).prod ν) = _
  rw [integral_prod_directionAtoms (jumpMeasure α) atom w hw f fm]
  · simp only [atomTest, Function.comp_apply]
  · intro k
    simp_rw [atomTest]
    exact scalar_phase_decrement_integrable hα hα₁ _

/-- The actual Euclidean vector used by the iid stable matrix law. -/
def scaledCoordinateAtom {n : ℕ} (α : ℝ) (v : Fin n → ℝ) (w : ℝ≥0∞) :
    EuclideanSpace ℝ (Fin n) :=
  atomScale α w • WithLp.toLp 2 v

/-- The literal atomic matrix readout, on the same finite product law
and with the same scaled vectors as in the volume formula. -/
theorem canonical_matrixLaw_eq_atomic {n : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (dir : A → Fin n → ℝ) (dm : ∀ i, Measurable (fun u => dir u i))
    (bound : ∀ u i, |dir u i| ≤ 1)
    (atom : J → A) (w : J → ℝ≥0∞) (hw : ∀ k, w k ≠ ∞) :
    letI := finite_directionAtoms atom w hw
    (markedCloud (directionAtoms atom w) α).map (matrixSum dir) =
      (Measure.pi fun _ : J => stableLaw α).map
        (atomicMatrix (fun k => scaledCoordinateAtom α (dir (atom k)) (w k))) := by
  let this := finite_directionAtoms atom w hw
  have eq := canonical_matrixLaw_eq_iid hα hα₁ dir dm bound atom w hw
  have read (s : J → ℝ) (i j : Fin n) :
      iidEntries α (dir ∘ atom) w s i j =
        atomicMatrix (fun k => scaledCoordinateAtom α (dir (atom k)) (w k)) s i j := by
    rw [atomicMatrix_eq_rankOneSum]
    simp only [iidEntries, Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, scaledCoordinateAtom, WithLp.ofLp_smul, Pi.smul_apply]
  change (markedCloud (directionAtoms atom w) α).map (canonicalEntries dir) =
    (Measure.pi fun _ : J => stableLaw α).map
      (fun s i j => atomicMatrix (fun k => scaledCoordinateAtom α (dir (atom k)) (w k)) s i j)
  rw [eq]
  exact congrArg (fun f => (Measure.pi fun _ : J => stableLaw α).map f)
    (funext fun s => funext fun i => funext fun j => read s i j)

/-- The vectors in the atomic volume formula, with `1/p = 1/(2*α)`
and the exact sphere coordinates used by the cloud. -/
def scaledSphereAtom {n : ℕ} (α : ℝ) (u : UnitDirections (Fin n)) (w : ℝ≥0∞) :
    EuclideanSpace ℝ (Fin n) :=
  scaledCoordinateAtom α u.val w

theorem weighted_sphere_matrixLaw_eq_atomic {n : ℕ} [Nonempty (Fin n)]
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (atom : J → UnitDirections (Fin n)) (w : J → ℝ≥0∞) (hw : ∀ k, w k ≠ ∞) :
    letI := finite_directionAtoms atom w hw
    (markedCloud (directionAtoms atom w) α).map (matrixSum Subtype.val) =
      (Measure.pi fun _ : J => stableLaw α).map (atomicMatrix (fun k => scaledSphereAtom α (atom k) (w k))) :=
  canonical_matrixLaw_eq_atomic hα hα₁ (A := UnitDirections (Fin n)) Subtype.val
    (fun i => ((continuous_apply i).comp continuous_subtype_val).measurable)
    unitDirection_bounded atom w hw

omit [Fintype J] in
/-- For the same positive masses the linear span is unchanged by the
`1/(2*α)` vector rescaling. -/
theorem scaled_range_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℝ} (v : J → E) (w : J → ℝ≥0∞) (hw₀ : ∀ k, w k ≠ 0) (hw : ∀ k, w k ≠ ∞) :
    Submodule.span ℝ (Set.range (fun k => atomScale α (w k) • v k)) =
      Submodule.span ℝ (Set.range v) := by
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))
  · rintro _ ⟨k, rfl⟩
    have hsc : atomScale α (w k) ≠ 0 := (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (hw₀ k) (hw k)) _).ne'
    have hm : atomScale α (w k) • v k ∈
        Submodule.span ℝ (Set.range (fun i => atomScale α (w i) • v i)) :=
      Submodule.subset_span (mem_range_self k)
    change v k ∈ Submodule.span ℝ (Set.range (fun i : J => atomScale α (w i) • v i))
    simpa only [smul_smul, inv_mul_cancel₀ hsc, one_smul] using
      Submodule.smul_mem _ (atomScale α (w k))⁻¹ hm

/-- The same vectors that model the independent stable sums also
produce the exact deterministic power integral, before taking a power
or forming a unit ball. -/
theorem weighted_power_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    {α : ℝ} (hα : 0 < α) (dir : D → E) (atom : J → D) (w : J → ℝ≥0∞)
    (hw : ∀ k, w k ≠ ∞) (x : E) :
    AtomicGaugeDerivatives.potential (2 * α) (fun k => atomScale α (w k) • dir (atom k)) x =
      ∫ u, |⟪dir u, x⟫_ℝ| ^ (2 * α) ∂directionAtoms atom w := by
  let f (u : D) : ℝ := |⟪dir u, x⟫_ℝ| ^ (2 * α)
  have inta (k : J) : Integrable f (w k • Measure.dirac (atom k)) :=
    (integrable_dirac (by simp)).smul_measure (hw k)
  change AtomicGaugeDerivatives.potential _ _ _ = ∫ u, f u ∂directionAtoms atom w
  rw [directionAtoms, integral_finsetSum_measure (fun k _ => inta k)]
  simp only [AtomicGaugeDerivatives.potential, integral_smul_measure, integral_dirac]
  apply Finset.sum_congr rfl
  intro k _
  have nonneg : 0 ≤ atomScale α (w k) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg nonneg, Real.mul_rpow nonneg (abs_nonneg _),
    atomScale_rpow hα, smul_eq_mul]

/-- Power-integral identity in exactly the coordinate notation of
the marked-sphere quadratic-form transform. -/
theorem weighted_sphere_power_eq_integral {n : ℕ} {α : ℝ} (hα : 0 < α)
    (atom : J → UnitDirections (Fin n)) (w : J → ℝ≥0∞) (hw : ∀ k, w k ≠ ∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    AtomicGaugeDerivatives.potential (2 * α) (fun k => scaledSphereAtom α (atom k) (w k)) x =
      ∫ u, |WithLp.ofLp x ⬝ᵥ u.val| ^ (2 * α) ∂directionAtoms atom w := by
  change AtomicGaugeDerivatives.potential (2 * α)
    (fun k => atomScale α (w k) • WithLp.toLp 2 (atom k).val) x = _
  rw [weighted_power_eq_integral hα (fun u : UnitDirections (Fin n) => WithLp.toLp 2 u.val) atom w hw]
  apply integral_congr_ae
  refine ae_of_all _ (fun u => ?_)
  change |⟪WithLp.toLp 2 u.val, x⟫_ℝ| ^ (2 * α) = |WithLp.ofLp x ⬝ᵥ u.val| ^ (2 * α)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Positive finite mass keeps every spherical atomic vector nonzero. -/
theorem scaledSphereAtom_ne_zero {n : ℕ} {α : ℝ} (u : UnitDirections (Fin n))
    {w : ℝ≥0∞} (hw₀ : w ≠ 0) (hw : w ≠ ∞) : scaledSphereAtom α u w ≠ 0 := by
  have hvec : WithLp.toLp 2 u.val ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
    intro eq
    have hz : u.val = 0 := congrArg WithLp.ofLp eq
    have hu := u.property
    simp [hz] at hu
  exact smul_ne_zero (Real.rpow_pos_of_pos (ENNReal.toReal_pos hw₀ hw) _).ne' hvec

end KiwiLean.R192.AtomicStableMatrixLaw
