module

public import KiwiLean.S0512.Measure

@[expose] public section

namespace KiwiLean.S0512

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurableSet_eq_id_const (a : ℝ) : MeasurableSet {x : ℝ | x = a} := by
  have h : {x : ℝ | x = a} = {x : ℝ | x ≤ a} ∩ {x : ℝ | a ≤ x} := by
    ext x
    simp [le_antisymm_iff]
  rw [h]
  exact (measurableSet_le measurable_id measurable_const).inter
    (measurableSet_le measurable_const measurable_id)

lemma measurable_lowQ (d l : ℝ) : Measurable (lowQ d l) := by
  unfold lowQ forecastE
  apply Measurable.ite (measurableSet_eq_id_const (1 - d)) measurable_const
  fun_prop

lemma measurable_forecastQ (d l : ℝ) : Measurable (forecastQ d l) := by
  unfold forecastQ
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) (measurable_lowQ d l)
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) _ measurable_const
  exact measurable_const.sub ((measurable_lowQ d l).comp (measurable_id.sub measurable_const))

lemma measurable_forecastF (d l : ℝ) : Measurable (forecastF d l) := by
  unfold forecastF
  apply Measurable.ite (measurableSet_eq_id_const 0) measurable_const
  exact (measurable_forecastQ d l).div measurable_id

lemma sub_half_sub_one_le_forecastQ {d l x : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l)
    (hc : 0 ≤ dualC d l) (hc1 : dualC d l ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    dualC d l / 2 - 1 ≤ forecastQ d l x := by
  have hd0 : 0 < d := by linarith
  have he : 0 < forecastE d := by unfold forecastE; linarith
  by_cases hxzero : x = 0
  · subst x
    rw [forecastQ, ite_eq_left (le_refl 0)]
    linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
    by_cases hxE : x ≤ forecastE d
    · have hq : forecastQ d l x = lowQ d l x := by
        simp [forecastQ, not_le_of_gt hxpos, hxE]
      rw [hq]
      exact sub_half_le_lowQ hd0 he hx0 hxE ha hc
    · by_cases hxd : x < d
      · have hq : forecastQ d l x = 0 := by
          simp [forecastQ, not_le_of_gt hxpos, hxE, hxd]
        rw [hq]
        linarith
      · rw [forecastQ_of_high hd hxpos hx1 (le_of_not_gt hxd)]
        have hlow := lowQ_le_half d l (x - d)
        linarith

lemma abs_mul_forecastF_le_one {d l : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l)
    (hc : 0 ≤ dualC d l) (hc1 : dualC d l ≤ 1) (x : ℝ) :
    |x * forecastF d l x| ≤ 1 := by
  rw [mul_forecastF, abs_le]
  by_cases hx0 : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · constructor
      · have h := sub_half_sub_one_le_forecastQ hd hd1 ha hc hc1 hx0 hx1
        linarith
      · have h := forecastQ_le_half hd hd1 ha hc hx0 hx1
        linarith
    · have hq : forecastQ d l x = 0 := by
        simp [forecastQ, show ¬x ≤ forecastE d by unfold forecastE; linarith,
          show ¬x < d by linarith, show ¬x ≤ 1 by linarith]
      rw [hq]
      norm_num
  · have hq : forecastQ d l x = 0 := by
      simp [forecastQ, le_of_not_ge hx0]
    rw [hq]
    norm_num

lemma measurableSet_eq_comp_const {X : Ω → ℝ} (hX : Measurable X) (a : ℝ) :
    MeasurableSet {ω | X ω = a} := by
  have h : {ω | X ω = a} = {ω | X ω ≤ a} ∩ {ω | a ≤ X ω} := by
    ext ω
    simp [le_antisymm_iff]
  rw [h]
  exact (measurableSet_le hX measurable_const).inter
    (measurableSet_le measurable_const hX)

def forecastZeroTest (x : ℝ) : ℝ := if x = 0 then 1 else 0

lemma measurable_forecastZeroTest : Measurable forecastZeroTest := by
  unfold forecastZeroTest
  exact Measurable.ite (measurableSet_eq_id_const 0) measurable_const measurable_const

lemma abs_forecastZeroTest_le_one (x : ℝ) : |forecastZeroTest x| ≤ 1 := by
  unfold forecastZeroTest
  split <;> norm_num

lemma ae_ne_zero_of_calibrated_of_eq_one [IsProbabilityMeasure μ]
    {B X : Ω → ℝ} (hB : Measurable B) (hX : Measurable X)
    (hB0 : ∀ ω, 0 ≤ B ω) (hB1 : ∀ ω, B ω ≤ 1)
    (hcal : BoundedTestCalibrated μ B X) :
    ∀ᵐ ω ∂μ, B ω = 1 → X ω ≠ 0 := by
  have hBint : Integrable B μ := by
    apply Integrable.of_bound hB.aestronglyMeasurable 1
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hB0 ω)]
    exact hB1 ω
  have hSet : MeasurableSet {ω | X ω = 0} := measurableSet_eq_comp_const hX 0
  have hEq : (fun ω => (B ω - X ω) * forecastZeroTest (X ω)) =
      {ω | X ω = 0}.indicator B := by
    funext ω
    by_cases h : X ω = 0 <;> simp [forecastZeroTest, h]
  have hzero := hcal forecastZeroTest measurable_forecastZeroTest
    ⟨1, abs_forecastZeroTest_le_one⟩
  rw [hEq] at hzero
  have hnonneg : 0 ≤ᵐ[μ] {ω | X ω = 0}.indicator B :=
    ae_of_all _ (Set.indicator_nonneg (fun ω _ => hB0 ω))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hBint.indicator hSet)).mp hzero
  filter_upwards [hae] with ω hω
  intro hBone hXzero
  simp [hXzero] at hω
  rw [hBone] at hω
  norm_num at hω

lemma calibrated_dual_expectation_bound_measure [IsProbabilityMeasure μ]
    {B X Y : Ω → ℝ} {d l : ℝ}
    (hB : Measurable B) (hX : Measurable X) (hY : Measurable Y)
    (hBbin : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    (hcalX : BoundedTestCalibrated μ B X) (hcalY : BoundedTestCalibrated μ B Y)
    (hd : 1 / 2 < d) (hd1 : d < 1) (hl0 : 0 ≤ l) (hlE : l ≤ forecastE d)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l) :
    probabilityDisagreement μ X Y d ≤
      dualA d l * probabilityPrior μ B + dualC d l * (1 - probabilityPrior μ B) := by
  obtain ⟨hM, had, hc0, hc1⟩ := dual_parameter_facts hd hd1 hl0 hlE
  have ha : 0 ≤ dualA d l := (by linarith : 0 ≤ d).trans had
  have hB0 : ∀ ω, 0 ≤ B ω := by
    intro ω
    rcases hBbin ω with h | h <;> simp [h]
  have hB1 : ∀ ω, B ω ≤ 1 := by
    intro ω
    rcases hBbin ω with h | h <;> simp [h]
  have haeX := ae_ne_zero_of_calibrated_of_eq_one hB hX hB0 hB1 hcalX
  have haeY := ae_ne_zero_of_calibrated_of_eq_one hB hY hB0 hB1 hcalY
  apply probabilityDisagreement_le_of_calibrated hB hX hY
    (measurable_forecastF d l) (measurable_forecastF d l) hB0 hB1
    hX0 hX1 hY0 hY1 hcalX hcalY
    (C := 1) (D := 1) (fun x _ _ => abs_mul_forecastF_le_one hd hd1 ha hc0 hc1 x)
    (fun x _ _ => abs_mul_forecastF_le_one hd hd1 ha hc0 hc1 x)
  filter_upwards [haeX, haeY] with ω hXne hYne
  simp only [disagreementIndicator, dualRHS]
  rcases hBbin ω with hBzero | hBone
  · rw [hBzero]
    simpa [disagreementIndicator, dualRHS, General.outcome] using
      (dual_pointwise_of_domain (d := d) (l := l) (X := X ω) (Y := Y ω) false
        hd hd1 hl0 hlE hbound (hX0 ω) (hX1 ω) (hY0 ω) (hY1 ω) (by simp))
  · have hx := hXne hBone
    have hy := hYne hBone
    rw [hBone]
    simpa [disagreementIndicator, dualRHS, General.outcome] using
      (dual_pointwise_of_domain (d := d) (l := l) (X := X ω) (Y := Y ω) true
        hd hd1 hl0 hlE hbound (hX0 ω) (hX1 ω) (hY0 ω) (hY1 ω) (fun _ => ⟨hx, hy⟩))

end

end KiwiLean.S0512
