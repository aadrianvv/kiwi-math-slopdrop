import KiwiLean.R404.ReservoirTaylorRemainder
import KiwiLean.R404.ReservoirProductApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The standardized centered characteristic product from moment budgets -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology

namespace KiwiLean.R404

theorem reservoir_array_centered_tendsto
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (μ : ∀ n, ι n → Measure ℕ) [∀ n i, IsProbabilityMeasure (μ n i)]
    (X : ∀ n, ι n → ℕ → ℝ) (s : ℕ → ℝ) {C : ℝ} (_hC : 0 ≤ C)
    (hs : ∀ n, 0 < s n) (hdiv : Tendsto s atTop atTop)
    (h1 : ∀ n i, Integrable (X n i) (μ n i))
    (h2 : ∀ n i, Integrable (fun k => X n i k ^ 2) (μ n i))
    (h3 : ∀ n i, Integrable (fun k => |X n i k| ^ 3) (μ n i))
    (hCenter : ∀ n i, (∫ k, X n i k ∂μ n i) = 0)
    (hVar : ∀ n, (∑ i, ∫ k, X n i k^2 ∂μ n i) = (s n)^2)
    (hThird : ∀ n, (∑ i, ∫ k, |X n i k|^3 ∂μ n i) ≤ C*(s n)^2)
    (hVarSq : ∀ n, (∑ i, (∫ k, X n i k^2 ∂μ n i)^2) ≤ C*(s n)^2)
    (z : ℝ) :
    Tendsto (fun n => ∏ i, ∫ k,
      Complex.exp ((((z/s n)*X n i k : ℝ):ℂ)*I) ∂μ n i)
      atTop (𝓝 (Real.exp (-(z^2/2)):ℂ)) := by
  let V (n : ℕ) (i : ι n) := ∫ k, X n i k^2 ∂μ n i
  let M (n : ℕ) (i : ι n) := ∫ k, |X n i k|^3 ∂μ n i
  let F (n : ℕ) (i : ι n) := ∫ k, Complex.exp ((((z/s n)*X n i k : ℝ):ℂ)*I) ∂μ n i
  let t (n : ℕ) := z/s n
  let v (n : ℕ) (i : ι n) := (t n)^2/2 * V n i
  let e (n : ℕ) (i : ι n) := (4+Real.exp 1)*|t n|^3 * M n i
  change Tendsto (fun n => ∏ i, F n i) atTop (𝓝 (Real.exp (-(z^2/2)):ℂ))
  have hv (n : ℕ) (i : ι n) : 0 ≤ v n i :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have he (n : ℕ) (i : ι n) : 0 ≤ e n i := by
    have H : 0 ≤ M n i := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
    dsimp [e]
    positivity
  have hf (n : ℕ) (i : ι n) : ‖F n i‖ ≤ 1 := by
    dsimp [F]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have f (k : ℕ) : ‖Complex.exp ((((z/s n)*X n i k : ℝ):ℂ)*I)‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re]
    simp_rw [f, integral_const,probReal_univ,one_smul]
  have sumV (n : ℕ) : (∑ i, v n i) = z^2/2 := by
    change (∑ i, (t n)^2/2*V n i) = z^2/2
    rw [← Finset.mul_sum, show ∑ i, V n i = (s n)^2 from hVar n]
    dsimp [t]
    field_simp [(hs n).ne']
  have hTaylor (n : ℕ) (i : ι n) :
      ‖F n i-((1-v n i:ℝ):ℂ)‖ ≤ e n i :=
    centeredCharacteristic_second_order (t n) (measurable_of_countable _) (h1 n i) (h2 n i)
      (h3 n i) (hCenter n i)
  have hInv : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiv
  have boundThird (n : ℕ) :
      (∑ i, e n i) ≤ ((4+Real.exp 1)*|z|^3*C)*(s n)⁻¹ := by
    change (∑ i, (4+Real.exp 1)*|t n|^3*M n i) ≤ _
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hThird n) (by positivity)).trans_eq ?_
    dsimp [t]
    rw [abs_div,abs_of_pos (hs n)]
    field_simp [(hs n).ne']
  have hEr : Tendsto (fun n => ∑ i, e n i) atTop (𝓝 0) :=
    squeeze_zero (fun n => Finset.sum_nonneg fun i _ => he n i) boundThird
      (by simpa only [mul_zero] using hInv.const_mul ((4+Real.exp 1)*|z|^3*C))
  have boundSq (n : ℕ) :
      (∑ i, (v n i)^2) ≤ ((z^2/2)^2*C)*((s n)⁻¹)^2 := by
    change (∑ i, ((t n)^2/2*V n i)^2) ≤ _
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hVarSq n) (sq_nonneg _)).trans_eq ?_
    dsimp [t]
    field_simp [(hs n).ne']
  have hSq : Tendsto (fun n => ∑ i, (v n i)^2) atTop (𝓝 0) :=
    squeeze_zero (fun n => Finset.sum_nonneg fun i _ => sq_nonneg _) boundSq
      (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
        (hInv.pow 2).const_mul ((z^2/2)^2*C))
  exact gaussian_product_tendsto F v e (z^2/2) hf hv sumV hTaylor hEr hSq

#print axioms reservoir_array_centered_tendsto

end KiwiLean.R404
