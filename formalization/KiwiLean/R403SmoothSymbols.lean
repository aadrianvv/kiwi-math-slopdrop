import KiwiLean.R403MeanCost
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# R403 Part II §3: Fourier kernels and scale invariance

The frequency convention of the R403 action is exp(i tx), so a smooth
symbol w corresponds to the Schwartz Fourier transform of ξ ↦ w(2πξ).
The dilated and compressed kernels have exactly the same L¹ cost.
-/

open Filter MeasureTheory SchwartzMap FourierTransform Set Topology
open scoped ENNReal ContDiff
noncomputable section
namespace KiwiLean.R403.Cotlar

theorem smooth_symbol {w : ℝ → ℝ} (hc : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) :
    ∃ k : ℝ → ℂ, Integrable k ∧ ∀ x, symbol k x = w x := by
  let c := 2 * Real.pi
  have hp : 0 < c := by unfold c; positivity
  let g := fun x ↦ Complex.ofReal (w (c*x))
  have hg : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (hc.comp (contDiff_const.mul contDiff_id))
  have hg' : HasCompactSupport g :=
    (hs.comp_homeomorph (Homeomorph.mulLeft₀ c hp.ne')).comp_left Complex.ofReal_zero
  let φ := hg'.toSchwartzMap hg
  let ψ : 𝓢(ℝ,ℂ) := 𝓕 φ
  refine ⟨ψ, ψ.integrable, fun x ↦ ?_⟩
  have he : symbol ψ x = 𝓕⁻ ψ (x/c) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    apply integral_congr_ae
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only [tone]
    have hi : 2 * Real.pi * inner ℝ t (x/c) = t*x := by
      change c * (x/c*t) = _
      field_simp
    rw [hi, Complex.ofReal_mul, smul_eq_mul, mul_comm]
  rw [he]
  unfold ψ
  rw [fourierInv_fourier_eq]
  change Complex.ofReal (w (c*(x/c))) = _
  rw [mul_div_cancel₀ _ hp.ne']

def scale (k : ℝ → ℂ) (R : ℝ) (t : ℝ) : ℂ := ↑R * k (R*t)

variable {k l : ℝ → ℂ} {R : ℝ}

lemma scale_integrable (hk : Integrable k) (hR : 0 < R) : Integrable (scale k R) :=
  (hk.comp_mul_left' hR.ne').const_mul _

lemma scale_norm (k : ℝ → ℂ) (hR : 0 < R) : (∫ t, ‖scale k R t‖) = ∫ t, ‖k t‖ := by
  simp only [scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ ‖k t‖),
    abs_of_pos (inv_pos.mpr hR), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

lemma scale_symbol (k : ℝ → ℂ) (hR : 0 < R) (x : ℝ) :
    symbol (scale k R) x = symbol k (x/R) := by
  have he (t : ℝ) : scale k R t * tone x t = ↑R * (k (R*t) * tone (x/R) (R*t)) := by
    unfold scale tone
    rw [Complex.ofReal_mul, Complex.ofReal_div,
      show ↑R * ↑t * ((x:ℂ)/↑R) = ↑t * ↑x by
        have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        field_simp]
    ring
  unfold symbol
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ k t * tone (x/R) t),
    abs_of_pos (inv_pos.mpr hR), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

lemma kernel_integrable (hk : Integrable k) (x : ℝ) : Integrable (fun t ↦ k t * tone x t) := by
  refine hk.norm.mono' (hk.aestronglyMeasurable.mul
    (show Continuous (tone x) by unfold tone; fun_prop).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun t ↦ by simp only [norm_mul, norm_tone, mul_one, le_refl]

lemma symbol_sub (hk : Integrable k) (hl : Integrable l) (x : ℝ) :
    symbol (k-l) x = symbol k x - symbol l x := by
  simp only [symbol, Pi.sub_apply, sub_mul, integral_sub (kernel_integrable hk x) (kernel_integrable hl x)]

theorem double_scale (hk : Integrable k) (hR : 0 < R) :
    (∫ t, ‖(scale k R - scale k R⁻¹) t‖) ≤ 2 * ∫ t, ‖k t‖ := by
  have h := scale_integrable hk hR
  have h' := scale_integrable hk (inv_pos.mpr hR)
  refine (integral_mono (h.sub h').norm (h.norm.add h'.norm) (fun t ↦ norm_sub_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h.norm h'.norm, scale_norm k hR, scale_norm k (inv_pos.mpr hR), two_mul]

#print axioms smooth_symbol
#print axioms scale_symbol
#print axioms double_scale
end KiwiLean.R403.Cotlar
