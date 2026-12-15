import KiwiLean.R192.StableBandCoupling

/-!
# R192 §1: actual independent equal-law samples from the anchored pool

Start from a single pooled array of genuine finite marked Poisson samples.
Color it independently and undo the dilation on the second output. The
result has two independent copies of one and the same actual band law.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.PooledBandMatrixLaw

open PositiveStableLaw StableJumpScaling StableGeometricBands FiniteMarkedPoisson
  FiniteMarkedThinning PaddedMarkedThinning CountableMarkedThinning MarkedIntensityTransport
  CloudConditionalColors FinitePoissonSplit StableBandCoupling

variable {A : Type*} [MeasurableSpace A] [Nonempty A]

private noncomputable def splitIndexed {ι E : Type*} [MeasurableSpace E]
    (z : (ι → ℕ × (ℕ → E)) × (ι → Set ℕ)) : (ι → Sample E) × (ι → Sample E) :=
  (fun k => (splitPadded (z.1 k, z.2 k)).1, fun k => (splitPadded (z.1 k, z.2 k)).2)

private theorem measurable_splitIndexed {ι E : Type*} [MeasurableSpace E] :
    Measurable (splitIndexed (ι := ι) (E := E)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (ℕ × (ℕ → E)) (Set ℕ) ι
  let d := MeasurableEquiv.arrowProdEquivProdArrow (Sample E) (Sample E) ι
  let f (x : ι → (ℕ × (ℕ → E)) × Set ℕ) (i : ι) := splitPadded (x i)
  have fm : Measurable f :=
    Measurable.of_eval (fun i => measurable_splitPadded.comp (measurable_pi_apply i))
  exact d.measurable.comp (fm.comp e.symm.measurable)

private theorem splitIndexed_law {ι E : Type*} [MeasurableSpace E] (rate : ι → ℝ≥0)
    (marks : ι → Measure E) [∀ k, IsProbabilityMeasure (marks k)] (p : I) :
    ((Measure.infinitePi (fun k => sampleLaw (rate k) (marks k))).prod
        (Measure.infinitePi (fun _ : ι => labelsLaw p))).map splitIndexed =
      (Measure.infinitePi (fun k => markedLaw (firstRate (rate k) p) (marks k))).prod
        (Measure.infinitePi (fun k => markedLaw (secondRate (rate k) p) (marks k))) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (ℕ × (ℕ → E)) (Set ℕ) ι
  let d := MeasurableEquiv.arrowProdEquivProdArrow (Sample E) (Sample E) ι
  let f (x : ι → (ℕ × (ℕ → E)) × Set ℕ) (k : ι) := splitPadded (x k)
  have fm : Measurable f := Measurable.of_eval (fun k => measurable_splitPadded.comp (measurable_pi_apply k))
  have eq : splitIndexed (ι := ι) (E := E) = d ∘ f ∘ e.symm := rfl
  rw [eq, ← Measure.map_map d.measurable (fm.comp e.symm.measurable),
    ← Measure.map_map fm e.symm.measurable, infinitePi_zip]
  change ((Measure.infinitePi (fun k => (sampleLaw (rate k) (marks k)).prod (labelsLaw p))).map
    (fun x k => splitPadded (x k))).map d = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_splitPadded)]
  simp_rw [splitPadded_law]
  exact infinitePi_unzip _ _

private theorem colorNormalizedIntensity {E : Type*} [MeasurableSpace E] [Nonempty E]
    (m : Measure E) [IsFiniteMeasure m] (p : I) :
    let rate := (m Set.univ).toNNReal
    (firstRate rate p : ℝ≥0∞) • normalize m = ENNReal.ofReal (p : ℝ) • m ∧
      (secondRate rate p : ℝ≥0∞) • normalize m = ENNReal.ofReal (1 - (p : ℝ)) • m := by
  dsimp
  let R := (m Set.univ).toNNReal
  have leftFactor : (firstRate R p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) * (R : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq (firstRate R p), ENNReal.coe_nnreal_eq R]
    change ENNReal.ofReal ((R : ℝ) * (p : ℝ)) = _
    rw [mul_comm, ENNReal.ofReal_mul p.2.1]
  have rightFactor : (secondRate R p : ℝ≥0∞) =
      ENNReal.ofReal (1 - (p : ℝ)) * (R : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq (secondRate R p), ENNReal.coe_nnreal_eq R]
    change ENNReal.ofReal ((R : ℝ) * (1 - (p : ℝ))) = _
    rw [mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]
  change (firstRate R p : ℝ≥0∞) • normalize m = _ ∧
    (secondRate R p : ℝ≥0∞) • normalize m = _
  simp only [leftFactor, rightFactor, ← smul_smul, R, normalize_reconstitute, and_self]

omit [Nonempty A] in
private theorem pooledBand_colors (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℤ) :
    ENNReal.ofReal (stableFirstProb α r : ℝ) • pooledBandIntensity ν α hr k = bandIntensity ν α hr k ∧
      ENNReal.ofReal (1 - (stableFirstProb α r : ℝ)) • pooledBandIntensity ν α hr k =
        scaledBandIntensity ν α hr k := by
  have eq := pooled_intensity_colors ν α hr
  dsimp at eq
  constructor
  · have h := congrArg (fun m : Measure (ℝ × A) => m.restrict (markedBand (bandBase r) k)) eq.1
    rw [Measure.restrict_smul, ← pooledBandIntensity_eq ν α hr k] at h
    exact h
  · have h := congrArg (fun m : Measure (ℝ × A) => m.restrict (markedBand (bandBase r) k)) eq.2
    rw [Measure.restrict_smul, ← pooledBandIntensity_eq ν α hr k, map_markedIntensity_mul ν α hr,
      Measure.restrict_smul] at h
    exact h

/-- The uncolored source, with finite rates and normalized marks
computed from the actual pooled intensity on each geometric band. -/
noncomputable def pooledSampler (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) : Measure (ℤ → ℕ × (ℕ → ℝ × A)) :=
  Measure.infinitePi (fun k =>
    sampleLaw ((pooledBandIntensity ν α hr k) Set.univ).toNNReal
      (normalize (pooledBandIntensity ν α hr k)))

noncomputable def pooledWithLabels (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) : Measure ((ℤ → ℕ × (ℕ → ℝ × A)) × (ℤ → Set ℕ)) :=
  (pooledSampler ν α hr).prod (Measure.infinitePi (fun _ : ℤ => labelsLaw (stableFirstProb α r)))

theorem pooledBand_split_law (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (pooledWithLabels ν α hr).map splitIndexed =
      (bandArrayLaw ν α hr).prod (scaledBandArrayLaw ν α hr) := by
  let m := pooledBandIntensity ν α hr
  let p := stableFirstProb α r
  let rate (k : ℤ) := (m k Set.univ).toNNReal
  let marks (k : ℤ) := normalize (m k)
  have instances (k : ℤ) : IsProbabilityMeasure (marks k) := by unfold marks m; infer_instance
  have eq := splitIndexed_law rate marks p
  change (pooledWithLabels ν α hr).map splitIndexed = _ at eq
  have first (k : ℤ) :
      markedLaw (firstRate (rate k) p) (marks k) = intensitySample (bandIntensity ν α hr k) := by
    rw [← intensitySample_smul]
    have h := (colorNormalizedIntensity (m k) p).1
    change (firstRate (rate k) p : ℝ≥0∞) • marks k = ENNReal.ofReal (p : ℝ) • m k at h
    rw [h]
    exact congrArg intensitySample (pooledBand_colors ν α hr k).1
  have second (k : ℤ) :
      markedLaw (secondRate (rate k) p) (marks k) = intensitySample (scaledBandIntensity ν α hr k) := by
    rw [← intensitySample_smul]
    have h := (colorNormalizedIntensity (m k) p).2
    change (secondRate (rate k) p : ℝ≥0∞) • marks k = ENNReal.ofReal (1 - (p : ℝ)) • m k at h
    rw [h]
    exact congrArg intensitySample (pooledBand_colors ν α hr k).2
  simpa only [first, second, bandArrayLaw, scaledBandArrayLaw] using eq

/-- Read the original-sized samples for both colors from the same
pooled experiment, undoing dilation of the second color. -/
noncomputable def splitAndUndo {r : ℝ} (hr : 0 < r)
    (z : (ℤ → ℕ × (ℕ → ℝ × A)) × (ℤ → Set ℕ)) :
    (ℤ → Sample (ℝ × A)) × (ℤ → Sample (ℝ × A)) :=
  Prod.map id (undoScale hr) (splitIndexed z)

omit [Nonempty A] in
theorem measurable_splitAndUndo {r : ℝ} (hr : 0 < r) :
    Measurable (splitAndUndo (A := A) hr) :=
  (measurable_id.prodMap (measurable_undoScale hr)).comp measurable_splitIndexed

/-- At the chosen anchor, the two original-sized marked arrays
are independent and have exactly the same actual probability law. -/
theorem pooledBand_equal_copies (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (pooledWithLabels ν α hr).map (splitAndUndo hr) =
      (bandArrayLaw ν α hr).prod (bandArrayLaw ν α hr) := by
  change (pooledWithLabels ν α hr).map (Prod.map id (undoScale hr) ∘ splitIndexed) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_undoScale hr)) measurable_splitIndexed,
    pooledBand_split_law, ← Measure.map_prod_map _ _ measurable_id (measurable_undoScale hr),
    Measure.map_id, undoScale_law]

/-- Any common measurable readout (in particular the sum of rank-one
terms when taken as a measurable matrix sample) has an exact iid law. -/
theorem pooledBand_readout_copies (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) {B : Type*} [MeasurableSpace B]
    {f : (ℤ → Sample (ℝ × A)) → B} (fm : Measurable f) :
    (pooledWithLabels ν α hr).map (Prod.map f f ∘ splitAndUndo hr) =
      ((bandArrayLaw ν α hr).map f).prod ((bandArrayLaw ν α hr).map f) := by
  rw [← Measure.map_map (fm.prodMap fm) (measurable_splitAndUndo hr), pooledBand_equal_copies,
    ← Measure.map_prod_map _ _ fm fm]

end KiwiLean.R192.PooledBandMatrixLaw
