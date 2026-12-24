import KiwiLean.R192.CountableMarkedThinning

/-!
# R192 §1: finite-intensity marked laws under changes of marks

A finite intensity determines the Poisson rate and normalized mark
measure. Pushing the marks forward commutes with this construction.
Zero intensity gives the single empty sample, so the dummy
normalization in the null case is irrelevant.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace KiwiLean.R192.MarkedIntensityTransport

open FiniteMarkedThinning

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Apply a map to every mark without altering the observed count. -/
def sampleMap (g : A → B) (z : Sample A) : Sample B :=
  ⟨z.1, fun i => g (z.2 i)⟩

private theorem measurable_pack' {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun k : ℕ => Fin k → X) n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)

theorem measurable_sampleMap {g : A → B} (gm : Measurable g) : Measurable (sampleMap g) := by
  intro S hS
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) n) _]
    (sampleMap g ⁻¹' S)
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  exact ((measurable_pack' n).comp
    (Measurable.of_eval (fun i : Fin n => gm.comp (measurable_pi_apply i)))) hS

theorem atCount_map (ν : Measure A) [IsProbabilityMeasure ν] {g : A → B} (gm : Measurable g)
    (n : ℕ) : (atCount ν n).map (sampleMap g) = atCount (ν.map g) n := by
  have : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
  have gm' : Measurable (fun x : Fin n → A => fun i : Fin n => g (x i)) :=
    Measurable.of_eval (fun i => gm.comp (measurable_pi_apply i))
  rw [atCount, Measure.map_map (measurable_sampleMap gm) (measurable_pack' n)]
  have h : (sampleMap g) ∘ Sigma.mk n =
      (Sigma.mk n) ∘ (fun x : Fin n → A => fun i : Fin n => g (x i)) := rfl
  rw [h, ← Measure.map_map (measurable_pack' n) gm']
  unfold tupleLaw atCount
  rw [Measure.pi_map_pi (fun _ => gm.aemeasurable)]
  rfl

theorem markedLaw_map (ν : Measure A) [IsProbabilityMeasure ν] {g : A → B} (gm : Measurable g)
    (r : ℝ≥0) : (markedLaw r ν).map (sampleMap g) = markedLaw r (ν.map g) := by
  unfold markedLaw
  rw [Measure.map_sum (measurable_sampleMap gm).aemeasurable]
  congrm Measure.sum fun n => ?_
  rw [Measure.map_smul (poissonMeasure r {n}) (measurable_sampleMap gm).aemeasurable, atCount_map ν gm n]

def emptySample (A : Type*) : Sample A := ⟨0, fun i => Fin.elim0 i⟩

theorem atCount_zero (ν : Measure A) [IsProbabilityMeasure ν] :
    atCount ν 0 = Measure.dirac (emptySample A) := by
  have eq : @Sigma.mk ℕ (fun k : ℕ => Fin k → A) 0 = (fun _ => emptySample A) := by
    funext f
    apply congrArg (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) 0)
    funext i
    exact Fin.elim0 i
  rw [atCount, eq, Measure.map_const, measure_univ, one_smul]

theorem markedLaw_zero (ν : Measure A) [IsProbabilityMeasure ν] :
    markedLaw 0 ν = Measure.dirac (emptySample A) := by
  ext S hS
  rw [markedLaw, Measure.sum_apply _ hS, tsum_eq_single 0]
  · rw [Measure.smul_apply, poissonMeasure_singleton, atCount_zero]
    simp
  · intro n hn
    rw [Measure.smul_apply, poissonMeasure_singleton]
    simp [hn]

variable [Nonempty A]

/-- The normalized mark law of a finite intensity. At zero mass its
choice will not affect any observed marks. -/
noncomputable def normalize (m : Measure A) : Measure A :=
  if m Set.univ = 0 then Measure.dirac (Classical.arbitrary A) else (m Set.univ)⁻¹ • m

instance (m : Measure A) [IsFiniteMeasure m] : IsProbabilityMeasure (normalize m) := by
  unfold normalize
  by_cases h : m Set.univ = 0
  · rw [ite_eq_left h]
    infer_instance
  · rw [ite_eq_right h]
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

noncomputable def intensitySample (m : Measure A) : Measure (Sample A) :=
  markedLaw (m Set.univ).toNNReal (normalize m)

instance (m : Measure A) [IsFiniteMeasure m] : IsProbabilityMeasure (intensitySample m) := by
  unfold intensitySample
  infer_instance

/-- The finite mass, regarded as an actual nonnegative real rate,
and the normalized mark law reconstruct the exact intensity. -/
theorem normalize_reconstitute (m : Measure A) [IsFiniteMeasure m] :
    ((m Set.univ).toNNReal : ℝ≥0∞) • normalize m = m := by
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _), normalize]
  by_cases h : m Set.univ = 0
  · rw [ite_eq_left h, h, zero_smul, Measure.measure_univ_eq_zero.mp h]
  · rw [ite_eq_right h, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

/-- This finite-intensity definition agrees with the exact
rate-and-probability form used by the conditional split. -/
theorem intensitySample_smul (ν : Measure A) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    intensitySample ((r : ℝ≥0∞) • ν) = markedLaw r ν := by
  have mass : ((r : ℝ≥0∞) • ν) Set.univ = r := by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  unfold intensitySample
  rw [mass, ENNReal.toNNReal_coe]
  by_cases h : r = 0
  · subst r
    have : IsFiniteMeasure (((0 : ℝ≥0) : ℝ≥0∞) • ν) := by
      rw [ENNReal.coe_zero, zero_smul]
      infer_instance
    rw [markedLaw_zero, markedLaw_zero]
  · have norm : normalize ((r : ℝ≥0∞) • ν) = ν := by
      rw [normalize, mass, ite_eq_right (by exact_mod_cast h), smul_smul,
        ENNReal.inv_mul_cancel (by exact_mod_cast h) ENNReal.coe_ne_top, one_smul]
    rw [norm]

variable [Nonempty B]

/-- The law of the whole finite sample commutes exactly with
pushing forward its finite intensity measure. -/
theorem intensitySample_map (m : Measure A) [IsFiniteMeasure m] {g : A → B} (gm : Measurable g) :
    (intensitySample m).map (sampleMap g) = intensitySample (m.map g) := by
  have : IsFiniteMeasure (m.map g) := Measure.isFiniteMeasure_map m g
  have mass : (m.map g) Set.univ = m Set.univ := by rw [Measure.map_apply gm MeasurableSet.univ, preimage_univ]
  unfold intensitySample
  rw [markedLaw_map (normalize m) gm, mass]
  by_cases h : m Set.univ = 0
  · rw [h, ENNReal.toNNReal_zero]
    have : IsFiniteMeasure (normalize m) := inferInstance
    have : IsProbabilityMeasure ((normalize m).map g) :=
      (Measure.isProbabilityMeasure_map_iff gm.aemeasurable).mpr inferInstance
    rw [markedLaw_zero, markedLaw_zero]
  · have norm : (normalize m).map g = normalize (m.map g) := by
      rw [normalize, normalize, mass, ite_eq_right h, ite_eq_right h,
        Measure.map_smul (m Set.univ)⁻¹ gm.aemeasurable]
    rw [norm]

end KiwiLean.R192.MarkedIntensityTransport
