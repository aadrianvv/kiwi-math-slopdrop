module

public import KiwiLean.S0512.GeneralRegimes
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

namespace KiwiLean.S0512

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section

structure MeasureAttainingLaw.{u} (d p g : ℝ) where
  Ω : Type u
  [inst : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  L : MeasureTriple μ
  prior_eq : probabilityPrior μ L.B = p
  disagreement_eq : probabilityDisagreement μ L.X L.Y d = g

def measureDisagreementValues.{u} (d p : ℝ) : Set ℝ :=
  {g | ∃ (π : ℝ) (_L : MeasureAttainingLaw.{u} d π g), min π (1 - π) = p}

def measureFixedPriorSup.{u} (d p : ℝ) : ℝ :=
  sSup (measureDisagreementValues.{u} d p)

def MeasureLawUpper.{u} (d p C : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : MeasureTriple μ),
    min (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) = p →
    probabilityDisagreement μ L.X L.Y d ≤ C

lemma values_upper_of_measureLawUpper {d p C : ℝ} (h : MeasureLawUpper.{u} d p C) :
    ∀ g ∈ measureDisagreementValues.{u} d p, g ≤ C := by
  rintro g ⟨π, L, hπ⟩
  unfold MeasureLawUpper at h
  have hu := @h L.Ω L.inst L.μ L.prob L.L (by rwa [L.prior_eq])
  rwa [L.disagreement_eq] at hu

lemma measureFixedPriorSup_eq_of_upper {d p C : ℝ}
    (hatt : C ∈ measureDisagreementValues.{u} d p) (hupper : MeasureLawUpper.{u} d p C) :
    measureFixedPriorSup.{u} d p = C := by
  have hu := values_upper_of_measureLawUpper hupper
  have hne : (measureDisagreementValues.{u} d p).Nonempty := ⟨C, hatt⟩
  have hbdd : BddAbove (measureDisagreementValues.{u} d p) := ⟨C, hu⟩
  unfold measureFixedPriorSup
  exact le_antisymm (csSup_le hne hu) (le_csSup hbdd hatt)

namespace MeasureTriple

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
  {μ : Measure Ω}

protected def map (e : Ω ≃ᵐ Θ) (L : MeasureTriple μ) : MeasureTriple (μ.map e) where
  B := L.B ∘ e.symm
  X := L.X ∘ e.symm
  Y := L.Y ∘ e.symm
  measurable_B := L.measurable_B.comp e.symm.measurable
  measurable_X := L.measurable_X.comp e.symm.measurable
  measurable_Y := L.measurable_Y.comp e.symm.measurable
  binary_B := fun ω => L.binary_B (e.symm ω)
  X_nonneg := fun ω => L.X_nonneg (e.symm ω)
  X_le_one := fun ω => L.X_le_one (e.symm ω)
  Y_nonneg := fun ω => L.Y_nonneg (e.symm ω)
  Y_le_one := fun ω => L.Y_le_one (e.symm ω)
  calibrated_X := by
    intro g hg hbound
    rw [integral_map_equiv e]
    simpa only [Function.comp_apply, e.symm_apply_apply] using L.calibrated_X g hg hbound
  calibrated_Y := by
    intro g hg hbound
    rw [integral_map_equiv e]
    simpa only [Function.comp_apply, e.symm_apply_apply] using L.calibrated_Y g hg hbound

lemma prior_map (e : Ω ≃ᵐ Θ) (L : MeasureTriple μ) :
    probabilityPrior (μ.map e) (L.map e).B = probabilityPrior μ L.B := by
  unfold probabilityPrior MeasureTriple.map
  rw [integral_map_equiv e]
  simp only [Function.comp_apply, e.symm_apply_apply]

lemma disagreement_map (e : Ω ≃ᵐ Θ) (L : MeasureTriple μ) (d : ℝ) :
    probabilityDisagreement (μ.map e) (L.map e).X (L.map e).Y d =
      probabilityDisagreement μ L.X L.Y d := by
  unfold probabilityDisagreement disagreementIndicator MeasureTriple.map
  rw [integral_map_equiv e]
  simp only [Function.comp_apply, e.symm_apply_apply]

end MeasureTriple

namespace MeasureAttainingLaw

variable {Θ : Type*} [MeasurableSpace Θ]

protected def map {d p g : ℝ} (L : MeasureAttainingLaw d p g)
    (e : @MeasurableEquiv L.Ω Θ L.inst inferInstance) :
    MeasureAttainingLaw d p g := by
  letI := L.inst
  letI := L.prob
  exact
    { Ω := Θ
      inst := inferInstance
      μ := L.μ.map e
      prob := inferInstance
      L := L.L.map e
      prior_eq := by rw [MeasureTriple.prior_map, L.prior_eq]
      disagreement_eq := by rw [MeasureTriple.disagreement_map, L.disagreement_eq] }

end MeasureAttainingLaw

namespace FiniteAttainingLaw

variable {d p g : ℝ}

def pmf (L : FiniteAttainingLaw d p g) : PMF L.Ω := by
  letI := L.inst
  apply PMF.ofFintype (fun ω => ENNReal.ofReal (L.mass ω))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => L.mass_nonneg i)]
  have h := L.mass_total
  unfold General.expectation at h
  simp only [one_mul] at h
  rw [h, ENNReal.ofReal_one]

lemma pmf_apply_toReal (L : FiniteAttainingLaw d p g) (ω : L.Ω) :
    (L.pmf ω).toReal = L.mass ω := by
  change (ENNReal.ofReal (L.mass ω)).toReal = L.mass ω
  exact ENNReal.toReal_ofReal (L.mass_nonneg ω)

def toMeasureTriple (L : FiniteAttainingLaw d p g)
    [MeasurableSpace L.Ω] [MeasurableSingletonClass L.Ω] :
    MeasureTriple L.pmf.toMeasure := by
  letI := L.inst
  exact
    { B := fun ω => General.outcome (L.B ω)
      X := L.X
      Y := L.Y
      measurable_B := measurable_of_finite _
      measurable_X := measurable_of_finite _
      measurable_Y := measurable_of_finite _
      binary_B := by
        intro ω
        cases L.B ω <;> simp [General.outcome]
      X_nonneg := L.X_nonneg
      X_le_one := L.X_le_one
      Y_nonneg := L.Y_nonneg
      Y_le_one := L.Y_le_one
      calibrated_X := by
        intro g _ _
        rw [PMF.integral_eq_sum]
        have h := General.correction_eq_zero L.calibratedX g
        simpa [General.correction, General.expectation, pmf_apply_toReal,
          smul_eq_mul, mul_comm] using h
      calibrated_Y := by
        intro g _ _
        rw [PMF.integral_eq_sum]
        have h := General.correction_eq_zero L.calibratedY g
        simpa [General.correction, General.expectation, pmf_apply_toReal,
          smul_eq_mul, mul_comm] using h }

lemma prior_toMeasureTriple (L : FiniteAttainingLaw d p g)
    [MeasurableSpace L.Ω] [MeasurableSingletonClass L.Ω] :
    probabilityPrior L.pmf.toMeasure L.toMeasureTriple.B =
      @General.prior L.Ω L.inst L.mass L.B := by
  let _ := L.inst
  change (∫ ω, General.outcome (L.B ω) ∂L.pmf.toMeasure) = _
  rw [PMF.integral_eq_sum]
  simp [General.prior, General.expectation, pmf_apply_toReal, smul_eq_mul, mul_comm]

lemma disagreement_toMeasureTriple (L : FiniteAttainingLaw d p g)
    [MeasurableSpace L.Ω] [MeasurableSingletonClass L.Ω] :
    probabilityDisagreement L.pmf.toMeasure L.toMeasureTriple.X L.toMeasureTriple.Y d =
      @General.disagreement L.Ω L.inst L.mass L.X L.Y d := by
  let _ := L.inst
  change (∫ ω, (if d ≤ |L.X ω - L.Y ω| then (1 : ℝ) else 0) ∂L.pmf.toMeasure) = _
  rw [PMF.integral_eq_sum]
  simp [General.disagreement, General.expectation, pmf_apply_toReal, smul_eq_mul, mul_comm]

def toMeasureAttainingLawBase (L : FiniteAttainingLaw d p g) :
    MeasureAttainingLaw.{0} d p g := by
  letI := L.inst
  letI : MeasurableSpace L.Ω := ⊤
  exact
    { Ω := L.Ω
      inst := ⊤
      μ := L.pmf.toMeasure
      prob := inferInstance
      L := L.toMeasureTriple
      prior_eq := by rw [prior_toMeasureTriple, L.prior_eq]
      disagreement_eq := by rw [disagreement_toMeasureTriple, L.disagreement_eq] }

def toMeasureAttainingLaw.{u} (L : FiniteAttainingLaw d p g) :
    MeasureAttainingLaw.{u} d p g := by
  letI : MeasurableSpace L.Ω := ⊤
  exact MeasureAttainingLaw.map L.toMeasureAttainingLawBase
    (MeasurableEquiv.ulift.{0, u} (α := L.Ω)).symm

end FiniteAttainingLaw

lemma mem_measureDisagreementValues_self {d p g : ℝ}
    (L : FiniteAttainingLaw d p g) (hp : p ≤ 1 / 2) :
    g ∈ measureDisagreementValues.{u} d p := by
  refine ⟨p, L.toMeasureAttainingLaw, ?_⟩
  rw [min_eq_left (by linarith)]

lemma mem_measureDisagreementValues_reflect {d p g : ℝ}
    (L : FiniteAttainingLaw d p g) (hp : p ≤ 1 / 2) :
    g ∈ measureDisagreementValues.{u} d p := by
  refine ⟨1 - p, L.reflect.toMeasureAttainingLaw, ?_⟩
  rw [show 1 - (1 - p) = p by ring, min_eq_right (by linarith)]

lemma measureFixedPriorSup_nonlinear_of_two_thirds {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hd2 : 2 / 3 ≤ d)
    (hp0 : 0 ≤ p) (hpS : p ≤ flatS d) :
    measureFixedPriorSup.{u} d p = nonlinearG d p := by
  have hpHalf : p ≤ 1 / 2 := hpS.trans (flatS_le_half_of_two_thirds hd hd1 hd2)
  apply measureFixedPriorSup_eq_of_upper
    (mem_measureDisagreementValues_self (nonlinearFiniteLaw hd hd1 hp0 hpS) hpHalf)
  intro Ω inst μ prob L hmin
  exact calibrated_nonlinear_upper_of_min_of_feasible_measure L hd hd1 hp0 hpS
    (feasiblePairRoot_of_e_le_third (by unfold forecastE; linarith)) hmin

lemma measureFixedPriorSup_flat_of_two_thirds {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hd2 : 2 / 3 ≤ d)
    (hpS : flatS d ≤ p) (hpHalf : p ≤ 1 / 2) :
    measureFixedPriorSup.{u} d p = flatS d := by
  have hSP := flatS_le_flatP_of_two_thirds hd hd1 hd2
  have hlaw := flatFiniteLaw (p := p) hd hd1
    (by simpa only [min_eq_left hSP] using hpS)
    (by simpa only [max_eq_right hSP] using
      hpHalf.trans (half_le_flatP_of_two_thirds hd hd1 hd2))
  apply measureFixedPriorSup_eq_of_upper (mem_measureDisagreementValues_self hlaw hpHalf)
  intro Ω inst μ prob L _hmin
  exact calibrated_unconstrained_upper_measure L hd hd1

lemma measureFixedPriorSup_nonlinear_of_le_threshold {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3) (hp0 : 0 ≤ p) (hp : p ≤ thresholdP d) :
    measureFixedPriorSup.{u} d p = nonlinearG d p := by
  have hd1 : d < 1 := by linarith
  have hpS : p ≤ flatS d := hp.trans (thresholdP_le_flatS hd hd2)
  have hpHalf : p ≤ 1 / 2 := hp.trans
    ((thresholdP_lt_flatP hd hd2).le.trans (flatP_lt_half hd hd2).le)
  apply measureFixedPriorSup_eq_of_upper
    (mem_measureDisagreementValues_self (nonlinearFiniteLaw hd hd1 hp0 hpS) hpHalf)
  intro Ω inst μ prob L hmin
  exact calibrated_nonlinear_upper_of_min_of_feasible_measure L hd hd1 hp0 hpS
    (feasiblePairRoot_of_le_thresholdP hd hd2 hp0 hp) hmin

lemma measureFixedPriorSup_affine {d p : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hp0 : thresholdP d ≤ p) (hpP : p ≤ flatP d) :
    measureFixedPriorSup.{u} d p = affineG d p := by
  have hpHalf : p ≤ 1 / 2 := hpP.trans (flatP_lt_half hd hd2).le
  apply measureFixedPriorSup_eq_of_upper
    (mem_measureDisagreementValues_self (affineFiniteLaw hd hd2 hp0 hpP) hpHalf)
  intro Ω inst μ prob L hmin
  exact calibrated_affine_upper_of_min_measure L hd hd2 hmin

lemma measureFixedPriorSup_flat_of_le_two_thirds {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3) (hpP : flatP d ≤ p) (hpHalf : p ≤ 1 / 2) :
    measureFixedPriorSup.{u} d p = flatS d := by
  have hd1 : d < 1 := by linarith
  have hPS := flatP_le_flatS_of_le_two_thirds hd hd1 hd2.le
  have hlaw := flatFiniteLaw (p := p) hd hd1
    (by simpa only [min_eq_right hPS] using hpP)
    (by simpa only [max_eq_left hPS] using
      hpHalf.trans (half_le_flatS_of_le_two_thirds hd hd1 hd2.le))
  apply measureFixedPriorSup_eq_of_upper (mem_measureDisagreementValues_self hlaw hpHalf)
  intro Ω inst μ prob L _hmin
  exact calibrated_unconstrained_upper_measure L hd hd1

lemma measureFixedPriorSup_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    measureFixedPriorSup.{u} (1 / 2) p = 2 * p := by
  apply measureFixedPriorSup_eq_of_upper
    (mem_measureDisagreementValues_self (halfFiniteLaw hp0 hp1) hp1)
  intro Ω inst μ prob L hmin
  have hu := calibrated_half_upper_min_measure L
  rwa [hmin] at hu

lemma measureFixedPriorSup_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    measureFixedPriorSup.{u} 1 p = 0 := by
  apply measureFixedPriorSup_eq_of_upper
    (mem_measureDisagreementValues_self (oneFiniteLaw hp0 (by linarith)) hp1)
  intro Ω inst μ prob L _hmin
  exact (probabilityDisagreement_one_eq_zero_measure L).le

theorem s0512_general_ranked_closure :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → measureFixedPriorSup.{u} (1 / 2) p = 2 * p) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → measureFixedPriorSup.{u} 1 p = 0) ∧
    (∀ d p : ℝ, 1 / 2 < d → d < 1 → 0 ≤ p → p ≤ 1 / 2 →
      measureFixedPriorSup.{u} d p =
        if 2 / 3 ≤ d then
          if p ≤ flatS d then nonlinearG d p else flatS d
        else
          if p ≤ thresholdP d then nonlinearG d p
          else if p ≤ flatP d then affineG d p else flatS d) := by
  refine ⟨(by intro p hp0 hp1; exact measureFixedPriorSup_half hp0 hp1),
    (by intro p hp0 hp1; exact measureFixedPriorSup_one hp0 hp1), ?_⟩
  intro d p hd hd1 hp0 hpHalf
  by_cases hd2 : 2 / 3 ≤ d
  · simp only [hd2, ↓reduceIte]
    by_cases hpS : p ≤ flatS d
    · simp only [hpS, ↓reduceIte]
      exact measureFixedPriorSup_nonlinear_of_two_thirds hd hd1 hd2 hp0 hpS
    · simp only [hpS, ↓reduceIte]
      exact measureFixedPriorSup_flat_of_two_thirds hd hd1 hd2 (le_of_not_ge hpS) hpHalf
  · have hd2' : d < 2 / 3 := lt_of_not_ge hd2
    simp only [hd2, ↓reduceIte]
    by_cases hp0' : p ≤ thresholdP d
    · simp only [hp0', ↓reduceIte]
      exact measureFixedPriorSup_nonlinear_of_le_threshold hd hd2' hp0 hp0'
    · simp only [hp0', ↓reduceIte]
      by_cases hpP : p ≤ flatP d
      · simp only [hpP, ↓reduceIte]
        exact measureFixedPriorSup_affine hd hd2' (le_of_not_ge hp0') hpP
      · simp only [hpP, ↓reduceIte]
        exact measureFixedPriorSup_flat_of_le_two_thirds hd hd2' (le_of_not_ge hpP) hpHalf

end

end KiwiLean.S0512
