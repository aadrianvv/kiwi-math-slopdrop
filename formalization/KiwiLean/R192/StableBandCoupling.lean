import KiwiLean.R192.StableGeometricBands
import KiwiLean.R192.MarkedIntensityTransport
import KiwiLean.R192.CloudConditionalColors

/-!
# R192 §1: one common-band coupling at an arbitrary positive anchor

Color the actual pooled sample, undo jump dilation on the second
color, and reindex by the geometric band shift. The resulting
complete marked arrays are independent with the same actual law.
This statement is for the chosen common bands at the fixed anchor.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.StableBandCoupling

open PositiveStableLaw StableJumpScaling StableGeometricBands FiniteMarkedPoisson
  FiniteMarkedThinning PaddedMarkedThinning CountableMarkedThinning MarkedIntensityTransport
  CloudConditionalColors FinitePoissonSplit

variable {A : Type*} [MeasurableSpace A] [Nonempty A]

noncomputable def bandIntensity (ν : Measure A) (α : ℝ) {r : ℝ} (_hr : 0 < r) (k : ℤ) :
    Measure (ℝ × A) :=
  ((jumpMeasure α).prod ν).restrict (markedBand (bandBase r) k)

instance (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    IsFiniteMeasure (bandIntensity ν α hr k) := by
  refine ⟨?_⟩
  rw [bandIntensity, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact markedBand_lt_top ν α (zero_lt_one.trans (bandBase_gt_one hr)) k

omit [Nonempty A] in
private theorem finite_smul (c : ℝ) (m : Measure (ℝ × A)) [IsFiniteMeasure m] :
    IsFiniteMeasure (ENNReal.ofReal c • m) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

noncomputable def scaledBandIntensity (ν : Measure A) (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    Measure (ℝ × A) :=
  ENNReal.ofReal (r ^ α) • bandIntensity ν α hr k

instance (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    IsFiniteMeasure (scaledBandIntensity ν α hr k) := finite_smul _ _

noncomputable def pooledBandIntensity (ν : Measure A) (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    Measure (ℝ × A) :=
  (1 + ENNReal.ofReal (r ^ α)) • bandIntensity ν α hr k

instance (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    IsFiniteMeasure (pooledBandIntensity ν α hr k) := by
  refine ⟨?_⟩
  rw [pooledBandIntensity, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
    (measure_lt_top _ _)

omit [Nonempty A] in
theorem pooledBandIntensity_eq (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℤ) :
    pooledBandIntensity ν α hr k =
      (((jumpMeasure α).prod ν) +
        Measure.map (Prod.map (fun t : ℝ => r * t) id) ((jumpMeasure α).prod ν)).restrict
      (markedBand (bandBase r) k) := by
  rw [pooled_markedIntensity ν α hr, Measure.restrict_smul]
  rfl

theorem bandSample_map (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (intensitySample (bandIntensity ν α hr k)).map (sampleMap (markedDilation A hr)) =
      intensitySample (scaledBandIntensity ν α hr (k + bandShift r)) := by
  rw [intensitySample_map _ (markedDilation A hr).measurable]
  exact congrArg intensitySample (map_restricted_markedBand ν α hr k)

theorem bandSample_unscale (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (intensitySample (scaledBandIntensity ν α hr (k + bandShift r))).map
        (sampleMap (markedDilation A hr).symm) =
      intensitySample (bandIntensity ν α hr k) := by
  rw [← bandSample_map ν α hr k, Measure.map_map
    (measurable_sampleMap (markedDilation A hr).symm.measurable)
    (measurable_sampleMap (markedDilation A hr).measurable)]
  have eq : sampleMap (markedDilation A hr).symm ∘ sampleMap (markedDilation A hr) = id := by
    funext z
    rcases z with ⟨n, f⟩
    apply congrArg (@Sigma.mk ℕ (fun k : ℕ => Fin k → ℝ × A) n)
    funext i
    exact (markedDilation A hr).symm_apply_apply (f i)
  rw [eq, Measure.map_id]

noncomputable def bandArrayLaw (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) : Measure (ℤ → Sample (ℝ × A)) :=
  Measure.infinitePi (fun k => intensitySample (bandIntensity ν α hr k))

noncomputable def scaledBandArrayLaw (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) : Measure (ℤ → Sample (ℝ × A)) :=
  Measure.infinitePi (fun k => intensitySample (scaledBandIntensity ν α hr k))

instance (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (bandArrayLaw ν α hr) := by unfold bandArrayLaw; infer_instance

instance (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (scaledBandArrayLaw ν α hr) := by unfold scaledBandArrayLaw; infer_instance

/-- Invert both the jump dilation and its induced index shift. -/
noncomputable def undoScale {r : ℝ} (hr : 0 < r) (z : ℤ → Sample (ℝ × A)) (k : ℤ) :
    Sample (ℝ × A) :=
  sampleMap (markedDilation A hr).symm (z (k + bandShift r))

omit [Nonempty A] in
theorem measurable_undoScale {r : ℝ} (hr : 0 < r) : Measurable (undoScale (A := A) hr) :=
  Measurable.of_eval (fun k =>
    (measurable_sampleMap (markedDilation A hr).symm.measurable).comp
      (measurable_pi_apply (k + bandShift r)))

/-- Dilation reversal identifies the complete second component
with exactly the base band law, not just its first moment. -/
theorem undoScale_law (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (scaledBandArrayLaw ν α hr).map (undoScale hr) = bandArrayLaw ν α hr := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => k + bandShift r
      invFun := fun k => k - bandShift r
      left_inv := by
        intro k
        change k + bandShift r - bandShift r = k
        omega
      right_inv := by
        intro k
        change k - bandShift r + bandShift r = k
        omega }
  let e' := MeasurableEquiv.piCongrLeft (fun _ : ℤ => Sample (ℝ × A)) e.symm
  let f (z : ℤ → Sample (ℝ × A)) (k : ℤ) := sampleMap (markedDilation A hr).symm (z k)
  have em : Measurable f := Measurable.of_eval (fun i =>
    (measurable_sampleMap (markedDilation A hr).symm.measurable).comp (measurable_pi_apply i))
  have er (z : ℤ → Sample (ℝ × A)) (k : ℤ) : e' z k = z (k + bandShift r) := by
    change MeasurableEquiv.piCongrLeft (fun _ => Sample (ℝ × A)) e.symm z k = z (e k)
    simpa only [e.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => Sample (ℝ × A)) z (e k))
  have eq : undoScale (A := A) hr = f ∘ e' := by
    funext z k
    change _ = sampleMap (markedDilation A hr).symm (e' z k)
    rw [er]
    rfl
  have pre : (scaledBandArrayLaw ν α hr).map e' =
      Measure.infinitePi (fun k => intensitySample (scaledBandIntensity ν α hr (e k))) := by
    unfold scaledBandArrayLaw
    simpa only [e.apply_symm_apply] using
      (Measure.infinitePi_map_piCongrLeft
        (fun k => intensitySample (scaledBandIntensity ν α hr (e k))) e.symm)
  rw [eq, ← Measure.map_map em e'.measurable, pre]
  change (Measure.infinitePi (fun k => intensitySample (scaledBandIntensity ν α hr (k + bandShift r)))).map
    (fun z k => sampleMap (markedDilation A hr).symm (z k)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_sampleMap (markedDilation A hr).symm.measurable)]
  simp_rw [bandSample_unscale]
  rfl

end KiwiLean.R192.StableBandCoupling
