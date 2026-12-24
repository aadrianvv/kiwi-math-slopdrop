import KiwiLean.R192.CountableMarkedCharacteristic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# R192: canonical and common-band clouds have the same characteristic functional

A signed test bounded by a constant times the jump size has
integrable phase decrement against the actual Gamma intensity.
Both available cloud samplers give the identical intensity
integral whenever the real test series is summable almost surely.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace KiwiLean.R192.StableCloudCharacteristic

open PositiveStableLaw MarkedStableLaplace SigmaFinitePoissonLaplace StableGeometricBands
  StableBandCoupling StableBandSummability MarkedIntensityTransport FiniteMarkedThinning
  FiniteMarkedPoisson FiniteMarkedCharacteristic CountableMarkedCharacteristic

private theorem phase_decrement_bound {t K w : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (hw : ‖w‖ ≤ K * t) :
    ‖phase w - 1‖ ≤ (2 * K + 4) * (1 - Real.exp (-t)) := by
  have den : 0 < 1 + t := by positivity
  have lower :
      t / (1 + t) ≤ 1 - Real.exp (-t) := by
    have e : Real.exp (-t) ≤ (1 + t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ den (by simpa only [add_comm] using Real.add_one_le_exp t)
    calc
      _ = 1 - (1 + t)⁻¹ := by field_simp; ring
      _ ≤ _ := sub_le_sub_left e _
  have nn : 0 ≤ 1 - Real.exp (-t) :=
    (div_nonneg ht den.le).trans lower
  by_cases le : t ≤ 1
  · have twice : t ≤ 2 * (t / (1 + t)) := by
      rw [← mul_div_assoc, le_div_iff₀ den]
      nlinarith [mul_nonneg ht (sub_nonneg.mpr le)]
    calc
      _ ≤ ‖w‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ K * t := hw
      _ ≤ K * (2 * (1 - Real.exp (-t))) := mul_le_mul_of_nonneg_left
        (twice.trans (mul_le_mul_of_nonneg_left lower zero_le_two)) hK
      _ ≤ _ := by nlinarith [mul_nonneg hK nn]
  · have half : (1 : ℝ) / 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ den]
      linarith
    calc
      _ ≤ ‖phase w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_phase, norm_one]; norm_num
      _ ≤ 4 * (1 - Real.exp (-t)) := by linarith [half.trans lower]
      _ ≤ _ := by nlinarith [mul_nonneg hK nn]

variable {A : Type*} [MeasurableSpace A]

theorem phase_decrement_integrable (ν : Measure A) [IsFiniteMeasure ν] {α K : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hK : 0 ≤ K) {g : ℝ × A → ℝ} (gm : Measurable g)
    (bound : ∀ z, ‖g z‖ ≤ K * mark z.1) :
    Integrable (fun z => phase (g z) - 1) ((jumpMeasure α).prod ν) := by
  have fi := (jump_decrement_integral ν hα hα₁ (b := fun _ : A => 1) measurable_const
    (fun _ => zero_le_one) (integrable_const ((1 : ℝ) ^ α))).1
  have fg : observable (fun _ : A => 1) = (fun z => mark z.1) := by funext z; simp [observable]
  rw [fg] at fi
  exact (fi.const_mul (2*K+4)).mono' ((measurable_phase.comp gm).sub measurable_const).aestronglyMeasurable
    (ae_of_all _ fun z => phase_decrement_bound (mark_nonneg _) hK (bound z))

variable [Nonempty A]

theorem canonical_cloud_characteristic (m : Measure A) [SigmaFinite m]
    {g : A → ℝ} (gm : Measurable g)
    (intg : Integrable (fun x => phase (g x) - 1) m)
    (finite : ∀ᵐ η ∂cloudLaw m, Summable (fun n => stratumSum g n η)) :
    (∫ η, phase (∑' n, stratumSum g n η) ∂cloudLaw m) =
      Complex.exp (∫ x, phase (g x) - 1 ∂m) := by
  have cover : m.restrict (⋃ i, stratum m i) = m := by rw [iUnion_stratum, Measure.restrict_univ]
  refine char_from_partition m (stratum m) (measurableSet_stratum m) (pairwiseDisjoint_stratum m)
    cover intg (measurable_stratumSum gm) (independent_stratumSum m gm) finite (fun n => ?_)
  have mp : MeasurePreserving (fun η : Cloud A => η n) (cloudLaw m)
      (sampleLaw (stratumRate m n) (stratumLaw m n)) := measurePreserving_eval_infinitePi _ n
  have phaseMeas : Measurable (fun z : ℕ × (ℕ → A) => phase (markedSum g z)) :=
    measurable_phase.comp (measurable_markedSum gm)
  let m' := m.restrict (stratum m n)
  have : IsFiniteMeasure m' := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact stratum_lt_top m n
  have mass : m' Set.univ = m (stratum m n) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have norm : MarkedIntensityTransport.normalize m' = stratumLaw m n := by
    unfold MarkedIntensityTransport.normalize stratumLaw ProbabilityTheory.cond
    rw [mass]
  have scaled : (stratumRate m n : ℝ≥0∞) • stratumLaw m n = m' := by
    rw [← norm, stratumRate, ← mass, normalize_reconstitute]
  change (∫ η, phase (markedSum g (η n)) ∂cloudLaw m) = _
  rw [← integral_map mp.measurable.aemeasurable phaseMeas.aestronglyMeasurable,
    mp.map_eq, char_sampleLaw_intensity _ _ gm]
  change _ = Complex.exp (∫ a, phase (g a) - 1 ∂m')
  rw [← scaled, integral_smul_measure, Complex.real_smul, ENNReal.coe_toReal]

set_option maxHeartbeats 2000000 in
theorem band_cloud_characteristic (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ}
    (hr : 0 < r) {g : ℝ × A → ℝ} (gm : Measurable g)
    (intg : Integrable (fun x => phase (g x) - 1) ((jumpMeasure α).prod ν))
    (finite : ∀ᵐ η ∂bandArrayLaw ν α hr, Summable (fun k : ℤ => observedSum g (η k))) :
    (∫ η, phase (∑' k : ℤ, observedSum g (η k)) ∂bandArrayLaw ν α hr) =
      Complex.exp (∫ x, phase (g x) - 1 ∂(jumpMeasure α).prod ν) := by
  let e := Equiv.intEquivNat.symm
  let s (n : ℕ) : Set (ℝ × A) := markedBand (bandBase r) (e n)
  let J := (jumpMeasure α).prod ν
  let dist (k : ℤ) := intensitySample (bandIntensity ν α hr k)
  have sm (n : ℕ) : MeasurableSet (s n) := measurableSet_markedBand _ _
  have dis : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    exact (Set.disjoint_left.mp ((pairwiseDisjoint_band (bandBase_gt_one hr))
      (fun h => ne (e.injective h)))) hi.1 hj.1
  have cover : ⋃ n, s n = Ioi (0 : ℝ) ×ˢ (Set.univ : Set A) := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨band_subset_positive (zero_lt_one.trans (bandBase_gt_one hr)) _ hn.1, mem_univ _⟩
    · intro h
      obtain ⟨k, hk⟩ := exists_mem_Ico_zpow h.1 (bandBase_gt_one hr)
      refine ⟨e.symm k, ?_⟩
      change z.1 ∈ band (bandBase r) (e (e.symm k)) ∧ z.2 ∈ Set.univ
      exact ⟨(e.apply_symm_apply k).symm ▸ hk, mem_univ _⟩
  have covered : J.restrict (⋃ n, s n) = J := by rw [cover, total_supported]
  have ind : iIndepFun (fun n (η : ℤ → Sample (ℝ × A)) => observedSum g (η (e n)))
      (bandArrayLaw ν α hr) :=
    (iIndepFun_infinitePi (P := dist) (X := fun _ => observedSum g)
      (fun _ => measurable_observedSum gm)).precomp e.injective
  have finite' : ∀ᵐ η ∂bandArrayLaw ν α hr, Summable (fun n : ℕ => observedSum g (η (e n))) :=
    finite.mono fun _ h => e.summable_iff.mpr h
  have moments (n : ℕ) : (∫ η, phase (observedSum g (η (e n))) ∂bandArrayLaw ν α hr) =
      Complex.exp (∫ z in s n, phase (g z) - 1 ∂J) := by
    have evalMap : (bandArrayLaw ν α hr).map (fun (η : ℤ → Sample (ℝ × A)) => η (e n)) =
        dist (e n) := Measure.infinitePi_map_eval dist _
    have ev : Measurable (fun η : ℤ → Sample (ℝ × A) => η (e n)) := measurable_pi_apply _
    have meas : Measurable (fun z : Sample (ℝ × A) => phase (observedSum g z)) :=
      measurable_phase.comp (measurable_observedSum gm)
    calc
      _ = ∫ z, phase (observedSum g z) ∂((bandArrayLaw ν α hr).map (fun η => η (e n))) :=
        (integral_map ev.aemeasurable meas.aestronglyMeasurable).symm
      _ = _ := by rw [evalMap]; exact char_intensitySample _ gm
  let X (n : ℕ) (η : ℤ → Sample (ℝ × A)) : ℝ := observedSum g (η (e n))
  have Xm (n : ℕ) : Measurable (X n) :=
    (measurable_observedSum gm).comp (measurable_pi_apply (e n))
  have result : (∫ η, phase (∑' n, X n η) ∂bandArrayLaw ν α hr) =
      Complex.exp (∫ z, phase (g z) - 1 ∂J) :=
    char_from_partition (μ := bandArrayLaw ν α hr) (g := g) (X := X)
      J s sm dis covered intg Xm ind finite' moments
  refine Eq.trans (integral_congr_ae ?_) result
  exact ae_of_all _ fun η => congrArg phase (e.tsum_eq (fun k => observedSum g (η k))).symm

end KiwiLean.R192.StableCloudCharacteristic
