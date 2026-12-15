import KiwiLean.R192.OppositeMomentTonelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # R192 §3: strict Eq. (6) from strict Eq. (3) on unequal positive lists -/
namespace KiwiLean.R192.StrictOppositeMoments
open MeasureTheory ProbabilityTheory Set
open R192.ResolventMonotonicity R192.ScalarMellinBeta
open R192.OppositeDeterminantIntegral R192.OppositeMomentKernel R192.OppositeMomentTonelli
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {n : ℕ}

local instance parameterMeasure_sigmaFinite (n : ℕ) : SigmaFinite (parameterMeasure n) := by
  unfold parameterMeasure
  infer_instance

theorem frequently_positive_unequal (i j : Fin n) (hij : i ≠ j) :
    ∃ᵐ r ∂parameterMeasure n, (∀ l, 0 < r l) ∧ r i ≠ r j := by
  classical
  let s (l : Fin n) : Set ℝ := if l = j then Ioo 3 4 else Ioo 1 2
  have hpos : 0 < parameterMeasure n (univ.pi s) := by
    unfold parameterMeasure
    rw [Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    suffices 0 < rayMeasure (s l) from this.ne'
    have hs (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : 0 < rayMeasure (Ioo a b) := by
      rw [rayMeasure, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr]
      · rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      · exact fun _ h => ha.trans_lt h.1
    by_cases h : l = j
    · simpa [s, h] using hs 3 4 (by norm_num) (by norm_num)
    · simpa [s, h] using hs 1 2 (by norm_num) (by norm_num)
  apply frequently_ae_iff.mpr
  refine (hpos.trans_le (measure_mono ?_)).ne'
  intro r hr
  have hmem (l : Fin n) : r l ∈ s l := hr l (mem_univ l)
  refine ⟨fun l => ?_, ?_⟩
  · by_cases h : l = j
    · have h' : (3 : ℝ) < r l := (show r l ∈ Ioo (3 : ℝ) 4 by simpa [s, h] using hmem l).1
      linarith
    · have h' : (1 : ℝ) < r l := (show r l ∈ Ioo (1 : ℝ) 2 by simpa [s, h] using hmem l).1
      linarith
  · have h₁ : r i < 2 := (show r i ∈ Ioo (1 : ℝ) 2 by simpa [s, hij] using hmem i).2
    have h₂ : (3 : ℝ) < r j := (show r j ∈ Ioo (3 : ℝ) 4 by simpa [s] using hmem j).1
    exact (show r i < r j by linarith).ne

section Random
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {S T : Ω → Mat n}

theorem opposite_moment_strict [IsProbabilityMeasure μ]
    (mS : Measurable S) (mT : Measurable T)
    (pS : ∀ᵐ ω ∂μ, (S ω).PosDef) (pT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    (independent : IndepFun S T μ) (sameLaw : IdentDistrib S T μ μ)
    {α β : ℝ} (βpos : 0 < β) (βlt : β < α) (αle : α ≤ 1)
    (input : MixedBound3 α S T μ) (i j : Fin n) (hij : i ≠ j)
    (strict : ∀ r : Fin n → ℝ, (∀ l, 0 < r l) → r i ≠ r j →
      splitMass α r < ∫ ω, anchorMixed (S ω) (T ω) r ∂μ) :
    ENNReal.ofReal ((Real.sin (Real.pi * β) / (α * Real.sin (Real.pi * (β / α))))^n) <
      (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β) ∂μ) *
        (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ (-β)) ∂μ) := by
  let L (r : Fin n → ℝ) := rayWeight β r * ENNReal.ofReal (splitMass α r)
  let R (r : Fin n → ℝ) := rayWeight β r *
    (∫⁻ ω, ENNReal.ofReal (anchorMixed (S ω) (T ω) r) ∂μ)
  have hR : Measurable R :=
    (measurable_rayWeight β).mul
      ((measurable_anchorMixed_joint mS mT).ennreal_ofReal.lintegral_prod_left)
  have hLfin : (∫⁻ r, L r ∂parameterMeasure n) ≠ ∞ := by
    change (∫⁻ r, rayWeight β r * ENNReal.ofReal (splitMass α r) ∂parameterMeasure n) ≠ ∞
    rw [parameter_lower_integral βpos βlt]
    exact ENNReal.ofReal_ne_top
  have leAE : L ≤ᵐ[parameterMeasure n] R :=
    (parameter_ae_positive n).mono (fun r hr => mul_le_mul_right
      (input.toNonnegative mS mT pS pT r hr) _)
  have neAE : ∃ᵐ r ∂parameterMeasure n, L r ≠ R r := by
    refine (frequently_positive_unequal i j hij).mono fun r ⟨hr, hrne⟩ => ?_
    have hn : 0 ≤ᵐ[μ] (fun ω => anchorMixed (S ω) (T ω) r) :=
      (pS.and pT).mono (fun ω h => (anchorMixed_mem_unit (S ω) (T ω) h.1 h.2 r hr).1)
    have hmass : 0 ≤ splitMass α r := by
      unfold splitMass
      exact Finset.prod_nonneg (fun l _ => inv_nonneg.mpr
        (add_nonneg zero_le_one (Real.rpow_nonneg (hr l).le _)))
    have hmr : ENNReal.ofReal (splitMass α r) <
        ∫⁻ ω, ENNReal.ofReal (anchorMixed (S ω) (T ω) r) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_anchorMixed mS mT pS pT r hr) hn]
      exact (ENNReal.ofReal_lt_ofReal_iff (hmass.trans_lt (strict r hr hrne))).2
        (strict r hr hrne)
    have hw : 0 < rayWeight β r := ENNReal.ofReal_pos.mpr
      (Finset.prod_pos (fun l _ => Real.rpow_pos_of_pos (hr l) _))
    exact (by simpa [L, R, mul_comm] using
      (ENNReal.mul_lt_mul_left hw.ne' ENNReal.ofReal_ne_top hmr).ne)
  have lower := lintegral_strict_mono_of_ae_le_of_frequently_ae_lt hR.aemeasurable hLfin leAE neAE
  have βltOne := βlt.trans_le αle
  rw [← opposite_sample_expectation_eq_product mS mT pS independent sameLaw β,
    anchor_sample_tonelli mS mT pS pT βpos βltOne]
  have hscale : 0 < (Real.sin (Real.pi * β) / Real.pi)^n :=
    pow_pos (sine_factor_pos βpos βltOne) _
  have hs := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hscale).ne'
    ENNReal.ofReal_ne_top lower
  rw [mul_comm _ (ENNReal.ofReal _), mul_comm _ (ENNReal.ofReal _)] at hs
  change ENNReal.ofReal ((Real.sin (Real.pi * β) / Real.pi)^n) *
    (∫⁻ r, rayWeight β r * ENNReal.ofReal (splitMass α r) ∂parameterMeasure n) < _ at hs
  rw [parameter_lower_integral βpos βlt, ← ENNReal.ofReal_mul hscale.le,
    ← mul_pow, normalized_mellin_factor βpos βlt] at hs
  exact hs

end Random
end
end KiwiLean.R192.StrictOppositeMoments
