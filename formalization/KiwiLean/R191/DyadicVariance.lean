module

public import KiwiLean.R191.EfronStein
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191 §5: summation of the visible-facet estimates

Dyadic shells above volume one are empty, so a bound uniform in an arbitrary
finite cutoff suffices. Weighted Cauchy–Schwarz and one term of the exponential
series give a fully explicit constant and avoid any exchange of infinite sums
and integrals. There is no independence hypothesis on the shell counts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace KiwiLean.R191

/-- Absorb any fixed power into the empty-cap exponential. -/
theorem power_exp_quarter_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u^k * Real.exp (-(u/4)) ≤ (k.factorial : ℝ) * 4^k := by
  have hp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp (u/4) (by positivity) k)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    u^k = (u/4)^k * 4^k := by rw [← mul_pow]; ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 4^k)).trans_eq (by ring)

/-- Dimension factor before the two geometric sums. -/
def shellFactor (d : ℕ) : ℝ :=
  2^(2*d) * ((3*d+5).factorial * (4:ℝ)^(3*d+5))

theorem shellFactor_nonneg (d : ℕ) : 0 ≤ shellFactor d := by
  unfold shellFactor
  positivity

private theorem half_sum_le (J : ℕ) :
    ∑ j ∈ range J, ((2:ℝ)⁻¹)^j ≤ 2 := by
  linarith [geom_sum_mul ((2:ℝ)⁻¹) J, show 0 ≤ ((2:ℝ)⁻¹)^J by positivity]

private theorem weighted_cauchy (J : ℕ) (h : ℕ → ℝ) :
    (∑ j ∈ range J, (2:ℝ)^j * h j)^2 ≤
      2 * ∑ j ∈ range J, ((2:ℝ)^j)^4 * (h j)^2 := by
  have ha (j : ℕ) : ((2:ℝ)⁻¹)^j * (((2:ℝ)^j)^2 * h j) = (2:ℝ)^j * h j := by
    rw [inv_pow]
    field_simp
  have hb (j : ℕ) : (((2:ℝ)^j)^2 * h j)^2 = ((2:ℝ)^j)^4 * (h j)^2 := by ring
  have hc := sum_mul_sq_le_sq_mul_sq (range J) (fun j => ((2:ℝ)⁻¹)^j)
    (fun j => ((2:ℝ)^j)^2 * h j)
  simp only [ha, hb] at hc
  apply hc.trans
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (half_sum_le J))
    (sum_nonneg fun _ _ => by positivity)
  refine sum_le_sum fun j _ => ?_
  have hl : ((2:ℝ)⁻¹)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [sq]
  exact mul_le_of_le_one_left (by positivity) hl

/-- After applying the wet-part comparison the `j`-th weighted second
moment is bounded by an explicit constant times `2⁻ʲ`. -/
theorem weighted_shell_le (d j : ℕ) {A L W w E : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hw : w ≤ L * ((2:ℝ)^j)^d * W)
    (hE : E ≤ A * (1+(2:ℝ)^j)^(2*d) * Real.exp (-((2:ℝ)^j/4)) * w) :
    ((2:ℝ)^j)^4 * E ≤ shellFactor d * A * L * W * ((2:ℝ)⁻¹)^j := by
  let u := (2:ℝ)^j
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu' : 0 < u := by linarith
  have hm : (1+u)^(2*d) ≤ (2*u)^(2*d) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [inv_pow]
  calc
    _ ≤ u^4 * (A * (1+u)^(2*d) * Real.exp (-(u/4)) * (L*u^d*W)) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
        (by positivity)
    _ ≤ u^4 * (A * (2*u)^(2*d) * Real.exp (-(u/4)) * (L*u^d*W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm hA) (Real.exp_pos _).le) (by positivity)) (by positivity)
    _ = 2^(2*d) * (u^(3*d+5) * Real.exp (-(u/4))) * A * L * W * u⁻¹ := by
      rw [mul_pow]
      field_simp
      ring
    _ ≤ shellFactor d * A * L * W * u⁻¹ := by
      unfold shellFactor
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (power_exp_quarter_le (3*d+5) hu'.le) (by positivity)) hA) hL) hW) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Passing from the shell second moments (8) to the add-one cost (9).
Here `q=1/n` for volume and `q=2^(d+1)` for the face change estimate;
`w j` is the wet volume at the `j`-th dyadic scale and `W` the reference volume. -/
theorem dyadic_gain_bound (μ : Measure Ω) (d J : ℕ) (D : Ω → ℝ)
    (H : ℕ → Ω → ℝ) (w : ℕ → ℝ) {A L q W : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hw₀ : 0 ≤ W)
    (hD : Integrable (fun z => D z ^ 2) μ)
    (hH : ∀ j ∈ range J, Integrable (fun z => H j z ^ 2) μ)
    (hchange : ∀ᵐ z ∂μ, |D z| ≤ q * ∑ j ∈ range J, (2:ℝ)^j * H j z)
    (hwet : ∀ j ∈ range J, w j ≤ L * ((2:ℝ)^j)^d * W)
    (hmoment : ∀ j ∈ range J, (∫ z, H j z ^ 2 ∂μ) ≤
      A * (1+(2:ℝ)^j)^(2*d) * Real.exp (-((2:ℝ)^j/4)) * w j) :
    (∫ z, D z ^ 2 ∂μ) ≤ 4 * shellFactor d * A * L * q^2 * W := by
  let G (j : ℕ) (z : Ω) := ((2:ℝ)^j)^4 * H j z ^ 2
  have hgi (j : ℕ) (hj : j ∈ range J) : Integrable (G j) μ :=
    (hH j hj).const_mul _
  have hle : (∫ z, D z ^ 2 ∂μ) ≤
      ∫ z, q^2 * (2 * ∑ j ∈ range J, G j z) ∂μ := by
    refine integral_mono_ae hD (((integrable_finsetSum _ hgi).const_mul 2).const_mul (q^2)) ?_
    filter_upwards [hchange] with z hz
    have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs, mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (weighted_cauchy J (fun j => H j z)) (sq_nonneg _))
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hgi] at hle
  have hs : (∑ j ∈ range J, ∫ z, G j z ∂μ) ≤ shellFactor d * A * L * W * 2 := by
    calc
      _ ≤ ∑ j ∈ range J, shellFactor d * A * L * W * ((2:ℝ)⁻¹)^j := by
        refine sum_le_sum fun j hj => ?_
        dsimp only [G]
        rw [integral_const_mul]
        exact weighted_shell_le d j hA hL hw₀ (hwet j hj) (hmoment j hj)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := shellFactor_nonneg d
        exact mul_le_mul_of_nonneg_left (half_sum_le J) (by positivity)
  exact hle.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg q)).trans_eq (by ring))



/-- Uniform arithmetic form of the binomial upper estimate, from the shell
second moments (8), the deterministic change bound and the wet comparison
(2). Use `a=1, b=1` for volume and `a=0, b=2^(d+1)` for a face count.
The reference scale is `1/(n+1)`, not the scale `1/n` for the older hull. -/
theorem binomial_variance_of_shells {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : Set α → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (d J a : ℕ) (H : ℕ → α × (Fin n → α) → ℝ) (w : ℝ → ℝ)
    {A L b : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (h₁ : Regular F (n+1)) (h₀ : Regular F n)
    (hw₀ : 0 ≤ w (1/((n:ℝ)+1)))
    (hwet : ∀ r : ℝ, 1 ≤ r → w (r/((n:ℝ)+1)) ≤ L * r^d * w (1/((n:ℝ)+1)))
    (hH : ∀ j ∈ range J, Integrable (fun z => H j z ^ 2) (μ.prod (iid μ n)))
    (hchange : ∀ᵐ z ∂μ.prod (iid μ n), |gain F n z| ≤
      b/(n:ℝ)^a * ∑ j ∈ range J, (2:ℝ)^j * H j z)
    (hmoment : ∀ j ∈ range J, (∫ z, H j z ^ 2 ∂μ.prod (iid μ n)) ≤
      A * (1+(2:ℝ)^j)^(2*d) * Real.exp (-((2:ℝ)^j/4)) * w ((2:ℝ)^j/n)) :
    variance (sample F (n+1)) (iid μ (n+1)) ≤
      (4 * shellFactor d * A * L * 2^d * (b*2^a)^2) *
      (((n:ℝ)+1) / (((n:ℝ)+1)^a)^2) * w (1/((n:ℝ)+1)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hw (j : ℕ) (_ : j ∈ range J) : w ((2:ℝ)^j/n) ≤
      L * 2^d * ((2:ℝ)^j)^d * w (1/((n:ℝ)+1)) := by
    let r := (2:ℝ)^j * ((n:ℝ)+1) / n
    have hu : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hr : 1 ≤ r := by
      apply (le_div_iff₀ hn₀).mpr
      exact (by linarith : 1 * (n:ℝ) ≤ 1 * ((n:ℝ)+1)).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    have hr' : r ≤ 2 * (2:ℝ)^j := by
      apply (div_le_iff₀ hn₀).mpr
      calc
        _ ≤ (2:ℝ)^j * (2*n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    have hm := hwet r hr
    rw [show r/((n:ℝ)+1) = (2:ℝ)^j / n by dsimp [r]; field_simp] at hm
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ hw₀)
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr' _) hL
  have hd := dyadic_gain_bound (μ.prod (iid μ n)) d J (gain F n) H
    (fun j => w ((2:ℝ)^j/n)) hA (by positivity : 0 ≤ L * 2^d) hw₀
    (h₁.integrable_gain_sq h₀ μ) hH hchange hw hmoment
  have hq : b/(n:ℝ)^a ≤ b*2^a / ((n:ℝ)+1)^a := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hb
  have hf := shellFactor_nonneg d
  refine (efronStein μ h₁ h₀).trans (mul_le_mul_of_nonneg_left hd (by positivity) |>.trans ?_)
  calc
    _ ≤ ((n:ℝ)+1) * (4 * shellFactor d * A * (L*2^d) *
        (b*2^a / ((n:ℝ)+1)^a)^2 * w (1/((n:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)) hw₀)
        (by positivity)
    _ = _ := by rw [div_pow]; ring

end KiwiLean.R191
