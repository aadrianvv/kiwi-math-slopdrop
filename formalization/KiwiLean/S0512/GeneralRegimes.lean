module

public import KiwiLean.S0512.GeneralDual
public import KiwiLean.S0512.Supremum

@[expose] public section

namespace KiwiLean.S0512

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure MeasureTriple (μ : Measure Ω) where
  B : Ω → ℝ
  X : Ω → ℝ
  Y : Ω → ℝ
  measurable_B : Measurable B
  measurable_X : Measurable X
  measurable_Y : Measurable Y
  binary_B : ∀ ω, B ω = 0 ∨ B ω = 1
  X_nonneg : ∀ ω, 0 ≤ X ω
  X_le_one : ∀ ω, X ω ≤ 1
  Y_nonneg : ∀ ω, 0 ≤ Y ω
  Y_le_one : ∀ ω, Y ω ≤ 1
  calibrated_X : BoundedTestCalibrated μ B X
  calibrated_Y : BoundedTestCalibrated μ B Y

namespace MeasureTriple

lemma B_nonneg (L : MeasureTriple μ) (ω : Ω) : 0 ≤ L.B ω := by
  rcases L.binary_B ω with h | h <;> simp [h]

lemma B_le_one (L : MeasureTriple μ) (ω : Ω) : L.B ω ≤ 1 := by
  rcases L.binary_B ω with h | h <;> simp [h]

lemma integrable_B (L : MeasureTriple μ) [IsFiniteMeasure μ] : Integrable L.B μ := by
  apply Integrable.of_bound L.measurable_B.aestronglyMeasurable 1
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (L.B_nonneg ω)]
  exact L.B_le_one ω

lemma boundedTestCalibrated_reflect {B X : Ω → ℝ}
    (hcal : BoundedTestCalibrated μ B X) :
    BoundedTestCalibrated μ (fun ω => 1 - B ω) (fun ω => 1 - X ω) := by
  intro g hg hbound
  obtain ⟨C, hC⟩ := hbound
  have hgref : Measurable (fun x => g (1 - x)) :=
    hg.comp (measurable_const.sub measurable_id)
  have h := hcal (fun x => g (1 - x)) hgref ⟨C, fun x => hC (1 - x)⟩
  have heq : (fun ω => (1 - B ω - (1 - X ω)) * g (1 - X ω)) =
      fun ω => -((B ω - X ω) * g (1 - X ω)) := by
    funext ω
    ring
  rw [heq, integral_neg, h, neg_zero]

protected def reflect (L : MeasureTriple μ) : MeasureTriple μ where
  B := fun ω => 1 - L.B ω
  X := fun ω => 1 - L.X ω
  Y := fun ω => 1 - L.Y ω
  measurable_B := measurable_const.sub L.measurable_B
  measurable_X := measurable_const.sub L.measurable_X
  measurable_Y := measurable_const.sub L.measurable_Y
  binary_B := by
    intro ω
    rcases L.binary_B ω with h | h
    · exact Or.inr (by rw [h]; norm_num)
    · exact Or.inl (by rw [h]; norm_num)
  X_nonneg := fun ω => by linarith [L.X_le_one ω]
  X_le_one := fun ω => by linarith [L.X_nonneg ω]
  Y_nonneg := fun ω => by linarith [L.Y_le_one ω]
  Y_le_one := fun ω => by linarith [L.Y_nonneg ω]
  calibrated_X := boundedTestCalibrated_reflect L.calibrated_X
  calibrated_Y := boundedTestCalibrated_reflect L.calibrated_Y

lemma prior_reflect (L : MeasureTriple μ) [IsProbabilityMeasure μ] :
    probabilityPrior μ L.reflect.B = 1 - probabilityPrior μ L.B := by
  unfold probabilityPrior MeasureTriple.reflect
  rw [integral_sub (integrable_const (1 : ℝ)) L.integrable_B]
  simp

lemma disagreement_reflect (L : MeasureTriple μ) (d : ℝ) :
    probabilityDisagreement μ L.reflect.X L.reflect.Y d =
      probabilityDisagreement μ L.X L.Y d := by
  unfold probabilityDisagreement disagreementIndicator MeasureTriple.reflect
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [show 1 - L.X ω - (1 - L.Y ω) = -(L.X ω - L.Y ω) by ring, abs_neg]

end MeasureTriple

lemma calibrated_nonlinear_upper_of_feasible_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hp : 0 ≤ p) (hpS : p ≤ flatS d)
    (hfeas : 0 ≤ feasiblePoly d (pairRoot d p))
    (hprior : probabilityPrior μ L.B = p) :
    probabilityDisagreement μ L.X L.Y d ≤ nonlinearG d p := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hl0, hlE⟩ := pairRoot_mem hd hd1 hp hpS
  obtain ⟨hM, had, hc0, hc1⟩ := dual_parameter_facts hd hd1 hl0 hlE
  have hbound : 2 * (1 - dualC d (pairRoot d p)) * forecastE d / d ≤
      dualA d (pairRoot d p) :=
    (dual_bound_iff_feasible hd0 hM).mpr hfeas
  have hupper := calibrated_dual_expectation_bound_measure
    L.measurable_B L.measurable_X L.measurable_Y L.binary_B
    L.X_nonneg L.X_le_one L.Y_nonneg L.Y_le_one L.calibrated_X L.calibrated_Y
    hd hd1 hl0 hlE hbound
  rw [hprior] at hupper
  have hpair : pairPrior d (pairRoot d p) = p := pairPrior_pairRoot hd0 hp
  have hh0 : 0 < high d (pairRoot d p) := by unfold high; linarith
  have hden : pairRoot d p + high d (pairRoot d p) ≠ 0 := by unfold high; linarith
  have hdual := pairPrior_dual_eq (d := d) (l := pairRoot d p) hh0.ne' hden hM.ne'
  rw [hpair] at hdual
  have hg := nonlinearG_pairPrior hd hd1 hl0 hlE
  rw [hpair] at hg
  rw [hdual, ← hg] at hupper
  exact hupper

lemma calibrated_affine_upper_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hprior : probabilityPrior μ L.B = p) :
    probabilityDisagreement μ L.X L.Y d ≤ affineG d p := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hL0, hLe⟩ := thresholdL_mem hd hd2
  obtain ⟨hM, _, _, _⟩ := dual_parameter_facts hd (by linarith) hL0.le hLe.le
  have hfeas : 0 ≤ feasiblePoly d (thresholdL d) := by rw [feasiblePoly_thresholdL hd2]
  have hbound : 2 * (1 - dualC d (thresholdL d)) * forecastE d / d ≤
      dualA d (thresholdL d) :=
    (dual_bound_iff_feasible hd0 hM).mpr hfeas
  have hupper := calibrated_dual_expectation_bound_measure
    L.measurable_B L.measurable_X L.measurable_Y L.binary_B
    L.X_nonneg L.X_le_one L.Y_nonneg L.Y_le_one L.calibrated_X L.calibrated_Y
    hd (by linarith) hL0.le hLe.le hbound
  rw [hprior, dual_line_eq_affineG hd hd2] at hupper
  exact hupper

lemma calibrated_nonlinear_upper_of_min_of_feasible_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hp : 0 ≤ p) (hpS : p ≤ flatS d)
    (hfeas : 0 ≤ feasiblePoly d (pairRoot d p))
    (hmin : min (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) = p) :
    probabilityDisagreement μ L.X L.Y d ≤ nonlinearG d p := by
  rcases le_total (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) with h | h
  · rw [min_eq_left h] at hmin
    exact calibrated_nonlinear_upper_of_feasible_measure L hd hd1 hp hpS hfeas hmin
  · rw [min_eq_right h] at hmin
    have hu := calibrated_nonlinear_upper_of_feasible_measure (p := p) L.reflect
      hd hd1 hp hpS hfeas (by rw [MeasureTriple.prior_reflect]; exact hmin)
    rwa [MeasureTriple.disagreement_reflect] at hu

lemma calibrated_affine_upper_of_min_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hmin : min (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) = p) :
    probabilityDisagreement μ L.X L.Y d ≤ affineG d p := by
  rcases le_total (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) with h | h
  · rw [min_eq_left h] at hmin
    exact calibrated_affine_upper_measure L hd hd2 hmin
  · rw [min_eq_right h] at hmin
    have hu := calibrated_affine_upper_measure (p := p) L.reflect hd hd2
      (by rw [MeasureTriple.prior_reflect]; exact hmin)
    rwa [MeasureTriple.disagreement_reflect] at hu

lemma measurable_unconstrainedF (d : ℝ) : Measurable (unconstrainedF d) := by
  unfold unconstrainedF
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

lemma abs_unconstrainedF_le_one {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (x : ℝ) :
    |unconstrainedF d x| ≤ 1 := by
  have hA : 1 ≤ 1 + forecastE d := by unfold forecastE; linarith
  have hA0 : 0 < 1 + forecastE d := by linarith
  by_cases hlow : x ≤ forecastE d
  · simp only [unconstrainedF, ite_eq_left hlow]
    rw [abs_of_pos (by positivity)]
    exact (div_le_one hA0).mpr hA
  · by_cases hhigh : d ≤ x
    · simp only [unconstrainedF, ite_eq_right hlow, ite_eq_left hhigh]
      rw [abs_div, abs_neg, abs_one, abs_of_pos hA0]
      exact (div_le_one hA0).mpr hA
    · simp [unconstrainedF, hlow, hhigh]

lemma abs_mul_unconstrainedF_le_one {d x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |x * unconstrainedF d x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hx0]
  calc
    x * |unconstrainedF d x| ≤ 1 * 1 :=
      mul_le_mul hx1 (abs_unconstrainedF_le_one hd hd1 x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul _

lemma calibrated_unconstrained_upper_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    probabilityDisagreement μ L.X L.Y d ≤ flatS d := by
  have h : probabilityDisagreement μ L.X L.Y d ≤
      flatS d * probabilityPrior μ L.B + flatS d * (1 - probabilityPrior μ L.B) := by
    apply probabilityDisagreement_le_of_calibrated L.measurable_B L.measurable_X L.measurable_Y
      (measurable_unconstrainedF d) (measurable_unconstrainedF d)
      (MeasureTriple.B_nonneg L) (MeasureTriple.B_le_one L)
      L.X_nonneg L.X_le_one L.Y_nonneg L.Y_le_one L.calibrated_X L.calibrated_Y
      (C := 1) (D := 1)
      (fun x hx0 hx1 => abs_mul_unconstrainedF_le_one hd hd1 hx0 hx1)
      (fun x hx0 hx1 => abs_mul_unconstrainedF_le_one hd hd1 hx0 hx1)
    filter_upwards [] with ω
    simp only [disagreementIndicator, dualRHS]
    rcases L.binary_B ω with hB | hB
    · rw [hB]
      simpa [General.outcome] using
        (unconstrained_dual_false hd hd1 (L.X_nonneg ω) (L.X_le_one ω)
          (L.Y_nonneg ω) (L.Y_le_one ω))
    · rw [hB]
      simpa [General.outcome] using
        (unconstrained_dual_true hd hd1 (L.X_nonneg ω) (L.X_le_one ω)
          (L.Y_nonneg ω) (L.Y_le_one ω))
  have hS : flatS d * probabilityPrior μ L.B + flatS d * (1 - probabilityPrior μ L.B) =
      flatS d := by ring
  rwa [hS] at h

lemma measurable_halfF : Measurable halfF := by
  unfold halfF
  apply Measurable.ite (measurableSet_eq_id_const 0) measurable_const
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) _ measurable_const
  fun_prop

lemma abs_mul_halfF_le_one (x : ℝ) : |x * halfF x| ≤ 1 := by
  rw [halfQ]
  split <;> norm_num

lemma calibrated_half_upper_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) :
    probabilityDisagreement μ L.X L.Y (1 / 2) ≤ 2 * probabilityPrior μ L.B := by
  have h : probabilityDisagreement μ L.X L.Y (1 / 2) ≤
      2 * probabilityPrior μ L.B + 0 * (1 - probabilityPrior μ L.B) := by
    apply probabilityDisagreement_le_of_calibrated L.measurable_B L.measurable_X L.measurable_Y
      measurable_halfF measurable_halfF (MeasureTriple.B_nonneg L) (MeasureTriple.B_le_one L)
      L.X_nonneg L.X_le_one L.Y_nonneg L.Y_le_one L.calibrated_X L.calibrated_Y
      (C := 1) (D := 1) (fun x _ _ => abs_mul_halfF_le_one x)
      (fun x _ _ => abs_mul_halfF_le_one x)
    filter_upwards [] with ω
    simp only [disagreementIndicator, dualRHS]
    rcases L.binary_B ω with hB | hB
    · rw [hB]
      simpa [General.outcome] using half_dual_false (L.X_nonneg ω) (L.Y_nonneg ω)
    · rw [hB]
      simpa [General.outcome] using
        (half_dual_true (L.X_nonneg ω) (L.X_le_one ω) (L.Y_nonneg ω) (L.Y_le_one ω))
  simpa using h

lemma calibrated_half_upper_min_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) :
    probabilityDisagreement μ L.X L.Y (1 / 2) ≤
      2 * min (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) := by
  have h₁ := calibrated_half_upper_measure L
  have h₂ := calibrated_half_upper_measure L.reflect
  rw [MeasureTriple.prior_reflect] at h₂
  rw [MeasureTriple.disagreement_reflect] at h₂
  rcases le_total (probabilityPrior μ L.B) (1 - probabilityPrior μ L.B) with h | h
  · rw [min_eq_left h]
    exact h₁
  · rw [min_eq_right h]
    exact h₂

namespace MeasureTriple

variable {μ : Measure Ω}

lemma ae_ne_zero_of_eq_one (L : MeasureTriple μ) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, L.B ω = 1 → L.X ω ≠ 0 :=
  ae_ne_zero_of_calibrated_of_eq_one L.measurable_B L.measurable_X
    (B_nonneg L) (B_le_one L) L.calibrated_X

lemma ae_ne_zero_of_eq_one_Y (L : MeasureTriple μ) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, L.B ω = 1 → L.Y ω ≠ 0 :=
  ae_ne_zero_of_calibrated_of_eq_one L.measurable_B L.measurable_Y
    (B_nonneg L) (B_le_one L) L.calibrated_Y

lemma ae_ne_one_of_eq_zero (L : MeasureTriple μ) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, L.B ω = 0 → L.X ω ≠ 1 := by
  have h := ae_ne_zero_of_calibrated_of_eq_one
    (B := fun ω => 1 - L.B ω) (X := fun ω => 1 - L.X ω)
    (measurable_const.sub L.measurable_B) (measurable_const.sub L.measurable_X)
    (fun ω => by linarith [L.B_le_one ω]) (fun ω => by linarith [L.B_nonneg ω])
    (boundedTestCalibrated_reflect L.calibrated_X)
  filter_upwards [h] with ω hω
  intro hB hX
  have hb : 1 - L.B ω = 1 := by rw [hB]; norm_num
  have hx := hω hb
  rw [hX] at hx
  norm_num at hx

lemma ae_ne_one_of_eq_zero_Y (L : MeasureTriple μ) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, L.B ω = 0 → L.Y ω ≠ 1 := by
  have h := ae_ne_zero_of_calibrated_of_eq_one
    (B := fun ω => 1 - L.B ω) (X := fun ω => 1 - L.Y ω)
    (measurable_const.sub L.measurable_B) (measurable_const.sub L.measurable_Y)
    (fun ω => by linarith [L.B_le_one ω]) (fun ω => by linarith [L.B_nonneg ω])
    (boundedTestCalibrated_reflect L.calibrated_Y)
  filter_upwards [h] with ω hω
  intro hB hY
  have hb : 1 - L.B ω = 1 := by rw [hB]; norm_num
  have hy := hω hb
  rw [hY] at hy
  norm_num at hy

end MeasureTriple

lemma probabilityDisagreement_one_eq_zero_measure [IsProbabilityMeasure μ]
    (L : MeasureTriple μ) : probabilityDisagreement μ L.X L.Y 1 = 0 := by
  have hae : disagreementIndicator L.X L.Y 1 =ᵐ[μ] 0 := by
    filter_upwards [L.ae_ne_zero_of_eq_one, L.ae_ne_zero_of_eq_one_Y,
      L.ae_ne_one_of_eq_zero, L.ae_ne_one_of_eq_zero_Y] with ω hX0 hY0 hX1 hY1
    change disagreementIndicator L.X L.Y 1 ω = 0
    by_cases hD : 1 ≤ |L.X ω - L.Y ω|
    · have hpair : (L.X ω = 0 ∧ L.Y ω = 1) ∨ (L.X ω = 1 ∧ L.Y ω = 0) := by
        rcases le_total (L.X ω) (L.Y ω) with hxy | hyx
        · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hD
          left
          constructor <;> linarith [L.X_nonneg ω, L.Y_le_one ω]
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hD
          right
          constructor <;> linarith [L.X_le_one ω, L.Y_nonneg ω]
      rcases hpair with ⟨hXzero, hYone⟩ | ⟨hXone, hYzero⟩
      · rcases L.binary_B ω with hB | hB
        · exact (hY1 hB hYone).elim
        · exact (hX0 hB hXzero).elim
      · rcases L.binary_B ω with hB | hB
        · exact (hX1 hB hXone).elim
        · exact (hY0 hB hYzero).elim
    · simp [disagreementIndicator, hD]
  unfold probabilityDisagreement
  rw [integral_congr_ae hae]
  simp

end

end KiwiLean.S0512
