module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! # The radial volume factor for an actual positively homogeneous gauge -/

namespace KiwiLean.R192.HomogeneousVolumeIntegral

open MeasureTheory Set Module
open scoped ENNReal Pointwise
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem volume_strict_sublevel {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (F : E → ℝ)
    (hom : ∀ (c : ℝ) (x : E), 0 < c → F (c • x) = c ^ p * F x) :
    volume {x | F x < t} = ENNReal.ofReal (t ^ ((finrank ℝ E : ℝ) / p)) * volume {x | F x < 1} := by
  let c := t ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hcp : c ^ p = t := by
    unfold c
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hset : {x | F x < t} = c • {x | F x < 1} := by
    ext x
    constructor
    · intro hx
      refine ⟨c⁻¹ • x, ?_, by simp [smul_smul, hc.ne']⟩
      have hh := hom c (c⁻¹ • x) hc
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hcp] at hh
      change F x < t at hx
      change F (c⁻¹ • x) < 1
      apply lt_of_mul_lt_mul_left ?_ ht.le
      simpa only [← hh, mul_one] using hx
    · rintro ⟨y, hy, rfl⟩
      change F (c • y) < t
      rw [hom c y hc, hcp]
      exact (mul_lt_mul_of_pos_left hy ht).trans_eq (mul_one t)
  rw [hset, Measure.addHaar_smul_of_nonneg volume hc.le]
  congr 2
  unfold c
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem lintegral_exp_neg_homogeneous {p : ℝ} (hp : 0 < p) (F : E → ℝ)
    (hF : Measurable F) (nonneg : ∀ x, 0 ≤ F x)
    (hom : ∀ (c : ℝ) (x : E), 0 < c → F (c • x) = c ^ p * F x) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(F x))) =
      ENNReal.ofReal (Real.Gamma (1 + (finrank ℝ E : ℝ) / p)) * volume {x | F x < 1} := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let g (t : ℝ) := ENNReal.ofReal (Real.exp (-t))
  have hm : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  have hx (x : E) : ENNReal.ofReal (Real.exp (-(F x))) =
      ∫⁻ t, (Ioi (F x)).indicator g t ∂ν := by
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have he : Ioi (F x) ∩ Ioi (0 : ℝ) = Ioi (F x) := inter_eq_left.mpr (Ioi_subset_Ioi (nonneg x))
    rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi (F x))
        (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)), integral_exp_neg_Ioi]
  simp_rw [hx]
  have hJoint : Measurable (fun z : E × ℝ => (Ioi (F z.1)).indicator g z.2) := by
    have hs : MeasurableSet {z : E × ℝ | F z.1 < z.2} :=
      measurableSet_lt (hF.comp measurable_fst) measurable_snd
    exact (hm.comp measurable_snd).indicator hs
  have hJoint' : AEMeasurable (Function.uncurry fun x : E => (Ioi (F x)).indicator g) (volume.prod ν) :=
    hJoint.aemeasurable
  rw [lintegral_lintegral_swap hJoint']
  have ht (t : ℝ) : (∫⁻ x : E, (Ioi (F x)).indicator g t) =
      g t * volume {x : E | F x < t} := by
    have hs : MeasurableSet {x : E | F x < t} := measurableSet_lt hF measurable_const
    have heq : (fun x : E => (Ioi (F x)).indicator g t) =
        {x : E | F x < t}.indicator (fun _ => g t) := by
      funext x
      rfl
    rw [heq, lintegral_indicator hs, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
  simp_rw [ht]
  have he :
      (∫⁻ t, g t * volume {x : E | F x < t} ∂ν) =
        ∫⁻ t, ENNReal.ofReal (Real.exp (-t) * t ^ ((finrank ℝ E : ℝ) / p)) *
          volume {x : E | F x < 1} ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [volume_strict_sublevel hp ht F hom, ← mul_assoc, show g t = ENNReal.ofReal (Real.exp (-t)) from rfl,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [he, lintegral_mul_const _ (by fun_prop)]
  have hs : 0 < 1 + (finrank ℝ E : ℝ) / p := by positivity
  have hpow : 1 + (finrank ℝ E : ℝ) / p - 1 = (finrank ℝ E : ℝ) / p := by ring
  have hi : Integrable (fun t : ℝ => Real.exp (-t) * t ^ ((finrank ℝ E : ℝ) / p)) ν := by
    exact hpow ▸ Real.GammaIntegral_convergent hs
  have hnn : 0 ≤ᵐ[ν] fun t => Real.exp (-t) * t ^ ((finrank ℝ E : ℝ) / p) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg ht.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, Real.Gamma_eq_integral hs, hpow]

end
end KiwiLean.R192.HomogeneousVolumeIntegral
