module

public import KiwiLean.R192.MixedDiscriminantIntegral
public import KiwiLean.R192.SpectralResolventIntegral

@[expose] public section

/-!
# R192 §3: deterministic opposite determinant sample

First take the determinant of the actual pointwise matrix
resolvent representation. Positivity of the odds permits the
determinant to commute with its genuine real CFC power. Write
the determinant as repeated slots of the existing mixed
discriminant, pull out the same positive scalar in every slot,
and use the finite product Bochner identity on the positive
parameter quadrant. No expectation or random coupling is used.
-/

namespace KiwiLean.R192.OppositeDeterminantIntegral

open Matrix MeasureTheory Set
open R192.MixedDiscriminantNormalized R192.MixedDiscriminantIntegral
open R192.ResolventMonotonicity R192.SpectralResolventIntegral
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

private theorem det_frame (B : Mat n) (h : B.IsHermitian) (d : Fin n → ℝ) :
    (frame h d).det = ∏ i, d i := by
  have same : (frame h d).det = (diagonal d).det := by
    rw [frame_apply, Unitary.conjStarAlgAut_apply, ← mixed_const, ← mixed_const]
    exact mixed_common_conjugation (fun _ => diagonal d) (h.eigenvectorUnitary : Mat n)
      (star (h.eigenvectorUnitary : Mat n)) (Unitary.coe_mul_star_self h.eigenvectorUnitary)
  rw [same, Matrix.det_diagonal]

private theorem rpow_prod_nonneg (d : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ d i)
    (β : ℝ) (s : Finset (Fin n)) :
    (∏ i ∈ s, d i) ^ β = ∏ i ∈ s, d i ^ β := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s ni ih =>
    rw [Finset.prod_insert ni, Finset.prod_insert ni,
      Real.mul_rpow (nonnegative i) (Finset.prod_nonneg (fun j _ => nonnegative j)), ih]

/-- Determinant of the genuine real continuous-functional-calculus
power of a positive semidefinite real finite matrix. -/
theorem det_cfc_rpow (B : Mat n) (nonnegative : B.PosSemidef) (β : ℝ) :
    (CFC.rpow B β).det = B.det ^ β := by
  let h := nonnegative.isHermitian
  calc
    _ = ∏ i, (h.eigenvalues i) ^ β := by
      rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real nonnegative.nonneg,
        cfc_in_frame h, det_frame]
    _ = (∏ i, h.eigenvalues i) ^ β :=
      (rpow_prod_nonneg h.eigenvalues nonnegative.eigenvalues_nonneg β Finset.univ).symm
    _ = _ := by rw [← det_frame B h h.eigenvalues, frame_eigenvalues]

/-- The determinant ratio at the normalized matrix. -/
theorem det_odds_ratio (B : Mat n) :
    (odds B).det = B.det / (1-B).det := by
  rw [odds, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]

/-- Lebesgue measure restricted to the strictly positive ray. -/
def rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

instance rayMeasure_sigmaFinite : SigmaFinite rayMeasure := by
  unfold rayMeasure
  infer_instance

/-- Each discriminant slot has its own positive resolvent parameter. -/
def parameterMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => rayMeasure)

theorem parameterMeasure_eq_restrict (n : ℕ) :
    parameterMeasure n =
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin n => Ioi (0 : ℝ))) :=
  (Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
    (fun _ => Ioi (0 : ℝ))).symm

/-- As in the paper, the product of the Mellin weights is outside
the actual mixed discriminant. -/
def weightedMixedResolvent (B : Mat n) (β : ℝ) (r : Fin n → ℝ) : ℝ :=
  (∏ i, r i ^ (β - 1)) * mixed (fun i => reweight (r i) B)

theorem weightedMixedResolvent_eq_slots (B : Mat n) (β : ℝ) (r : Fin n → ℝ) :
    weightedMixedResolvent B β r =
      mixed (fun i => r i ^ (β - 1) • reweight (r i) B) :=
  (mixed_smul_slots (fun i => reweight (r i) B) (fun i => r i ^ (β - 1))).symm

/-- Absolute integrability is proved from actual integrability of
each matrix-valued slot, not assumed for the product integrand. -/
theorem integrable_weightedMixedResolvent {B : Mat n} (hB : B.PosDef) (hC : (1-B).PosDef)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    Integrable (weightedMixedResolvent B β) (parameterMeasure n) := by
  change Integrable (fun r => weightedMixedResolvent B β r) (parameterMeasure n)
  simp_rw [weightedMixedResolvent_eq_slots]
  exact integrable_mixed_product (fun _ : Fin n => rayMeasure)
    (fun _ r => r ^ (β - 1) • reweight r B)
    (fun _ => integrableOn_matrix_resolvent hB hC βpos βlt)

theorem weightedMixedResolvent_nonneg_of_positive {B : Mat n} (hB : B.PosDef) (hC : (1-B).PosDef)
    (β : ℝ) (r : Fin n → ℝ) (positive : ∀ i, 0 < r i) :
    0 ≤ weightedMixedResolvent B β r := by
  have B0 := hB.posSemidef.nonneg
  have B1 : B ≤ 1 := Matrix.le_iff.mpr hC.posSemidef
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (positive i).le _))
    (mixed_nonneg _ (fun i => (reweight_mem_interval (positive i) B0 B1).1.posSemidef))

theorem weightedMixedResolvent_nonneg_ae {B : Mat n} (hB : B.PosDef) (hC : (1-B).PosDef) (β : ℝ) :
    0 ≤ᵐ[parameterMeasure n] weightedMixedResolvent B β := by
  have each (i : Fin n) : ∀ᵐ r : Fin n → ℝ ∂parameterMeasure n, 0 < r i :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => rayMeasure) (i := i)).eventually
      (ae_restrict_mem measurableSet_Ioi)
  exact (ae_all_iff.mpr each).mono (fun r hr => weightedMixedResolvent_nonneg_of_positive hB hC β r hr)

/-- The nonnegative integral is the same finite scalar integral,
in a form suitable for a later Tonelli argument. -/
theorem lintegral_weightedMixedResolvent {B : Mat n} (hB : B.PosDef) (hC : (1-B).PosDef)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    (∫⁻ r, ENNReal.ofReal (weightedMixedResolvent B β r) ∂parameterMeasure n) =
      ENNReal.ofReal (∫ r, weightedMixedResolvent B β r ∂parameterMeasure n) :=
  (ofReal_integral_eq_lintegral_ofReal
    (integrable_weightedMixedResolvent hB hC βpos βlt)
    (weightedMixedResolvent_nonneg_ae hB hC β)).symm

theorem integral_weightedMixedResolvent {B : Mat n} (hB : B.PosDef) (hC : (1-B).PosDef)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    (∫ r, weightedMixedResolvent B β r ∂parameterMeasure n) =
      (∫ r in Ioi (0 : ℝ), r ^ (β - 1) • reweight r B).det := by
  simp_rw [weightedMixedResolvent_eq_slots]
  calc
    _ = mixed (fun _ : Fin n => ∫ r, r ^ (β - 1) • reweight r B ∂rayMeasure) :=
      integral_mixed_product (fun _ : Fin n => rayMeasure) (fun _ r => r ^ (β - 1) • reweight r B)
        (fun _ => integrableOn_matrix_resolvent hB hC βpos βlt)
    _ = _ := mixed_const _

theorem sine_factor_pos {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    0 < Real.sin (Real.pi * β) / Real.pi :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos βpos)
    ((mul_lt_iff_lt_one_right Real.pi_pos).2 βlt)) Real.pi_pos

theorem sine_factor_pow_pos (n : ℕ) {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    0 < (Real.sin (Real.pi * β) / Real.pi)^n := pow_pos (sine_factor_pos βpos βlt) n

/-- The exact deterministic Eq. (6) sample on the normalized
matrix; the power of the scalar prefactor is the slot count. -/
theorem det_ratio_power_eq_mixed_integral {B : Mat n} (hB : B.PosDef) (hC : (1-B).PosDef)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    (B.det / (1-B).det) ^ β =
      (Real.sin (Real.pi * β) / Real.pi)^n *
        (∫ r, weightedMixedResolvent B β r ∂parameterMeasure n) := by
  let c := Real.sin (Real.pi * β) / Real.pi
  let V := ∫ r in Ioi (0 : ℝ), r ^ (β - 1) • reweight r B
  calc
    _ = (CFC.rpow (odds B) β).det := by
      rw [det_cfc_rpow _ (odds_posDef hB hC).posSemidef, det_odds_ratio]
    _ = mixed (fun _ => c • V) := by
      rw [rpow_odds_eq_resolvent_integral hB hC βpos βlt, mixed_const]
    _ = c^n * V.det := by
      rw [mixed_smul_slots (fun _ => V) (fun _ => c), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mixed_const]
    _ = _ := by rw [integral_weightedMixedResolvent hB hC βpos βlt]

theorem det_ratio_of_common_conjugation {B S T W : Mat n} (unit : IsUnit W) (hT : T.PosDef)
    (first : B = W * S * star W) (second : 1-B = W * T * star W) :
    B.det / (1-B).det = S.det / T.det := by
  rw [second, first]
  simp only [Matrix.det_mul]
  have wd : W.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  have swd : (star W).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit.star)
  field_simp [wd, swd, hT.det_pos.ne']

/-- The actual opposite determinant sample for two matrices
whose normalized forms use the same invertible congruence.
The two displayed normalization equations are the interface to
the independent pointwise matrix normalization. -/
theorem opposite_det_sample_eq_mixed_integral {B S T W : Mat n}
    (hS : S.PosDef) (hT : T.PosDef) (unit : IsUnit W)
    (first : B = W * S * star W) (second : 1-B = W * T * star W)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    S.det ^ β * T.det ^ (-β) =
      (Real.sin (Real.pi * β) / Real.pi)^n *
        (∫ r, weightedMixedResolvent B β r ∂parameterMeasure n) := by
  have hB : B.PosDef := by rw [first]; exact unit.posDef_star_right_conjugate_iff.mpr hS
  have hC : (1-B).PosDef := by rw [second]; exact unit.posDef_star_right_conjugate_iff.mpr hT
  rw [Real.rpow_neg hT.det_pos.le, ← div_eq_mul_inv, ← Real.div_rpow hS.det_pos.le hT.det_pos.le,
    ← det_ratio_of_common_conjugation unit hT first second]
  exact det_ratio_power_eq_mixed_integral hB hC βpos βlt

end

end KiwiLean.R192.OppositeDeterminantIntegral
