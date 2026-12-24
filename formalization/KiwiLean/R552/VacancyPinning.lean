import KiwiLean.R552.SecantLimit
import KiwiLean.R552.VacancyCoefficient

/-!
# Pinning the multiplicative constant from one competing coefficient

The fixed coefficient controls the height at one twice: it first
prevents an unbounded negative log height, and after the secant
argument it forces the exact limiting value.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Nat
namespace KiwiLean.R552.Window

variable {σ : ℕ → Multiset ℝ} {r a : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {j : ℕ}

lemma coefficient_floor (hv : ∀ᶠ n in atTop, Valid (σ n))
    (ha : Tendsto a atTop (𝓝 1))
    (hc : ∀ᶠ n in atTop, a n ≤ (j ! : ℝ) * (Real.exp (r n) * (law (σ n)).coeff j)) :
    ∀ᶠ n in atTop, Real.log (1/(2*(j ! : ℝ))) ≤ r n := by
  filter_upwards [hv,hc,ha.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with n hvn hcn han
  have hh := mul_le_mul_of_nonneg_left (law_coeff_le_one hvn j) (Real.exp_pos (r n)).le
  rw [Real.log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity)]
  linarith only [han,hcn,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j.factorial)]

theorem pin_height (hv : ∀ᶠ n in atTop, Valid (σ n))
    (ha : Tendsto a atTop (𝓝 1))
    (hc : ∀ᶠ n in atTop, a n ≤ (j ! : ℝ) * (Real.exp (r n) * (law (σ n)).coeff j))
    (hf : ∀ T, 0 ≤ T → Tendsto (fun n => F n T) atTop (𝓝 (1+T)))
    (hu : ∀ T, 0 ≤ T → ∀ᶠ n in atTop, r n + growth (σ n) T ≤ F n T)
    (hi : ∀ T U, 0 ≤ T → T ≤ U → ∀ᶠ n in atTop,
      F n U - F n T ≤ growth (σ n) U - growth (σ n) T) :
    Tendsto r atTop (𝓝 1) := by
  have h : Control σ r F (-Real.log (1/(2*(j ! : ℝ)))) :=
    ⟨hv,by simpa only [neg_neg] using coefficient_floor hv ha hc,hf,hu,hi⟩
  have hm : Tendsto (fun n => mass (σ n)) atTop (𝓝 1) := by
    simpa only [mass,mul_zero,add_zero] using
      h.center_limit.add (h.vanishing_curvature.const_mul 2)
  have he : Tendsto (fun n => a n * Real.exp (center (σ n)) / (mass (σ n))^j)
      atTop (𝓝 (Real.exp 1)) := by
    simpa only [one_mul,one_pow,div_one] using!
      (ha.mul h.center_limit.rexp).div (hm.pow j) (by positivity)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    filter_upwards [hv,hc,hm.eventually (lt_mem_nhds zero_lt_one),
      he.eventually (lt_mem_nhds (Real.exp_lt_exp.mpr hy))] with n hvn hcn hmn hen
    have hz := mul_le_mul_of_nonneg_right hcn (Real.exp_pos (center (σ n))).le
    have ht := mul_le_mul_of_nonneg_left (poisson_upper hvn j) (Real.exp_pos (r n)).le
    apply Real.exp_lt_exp.mp
    refine lt_of_lt_of_le hen ((div_le_iff₀ (pow_pos hmn j)).mpr ?_)
    linarith only [hz,ht]
  · intro y hy
    have hh := (hf 0 le_rfl).eventually (gt_mem_nhds (show 1+0 < y by simpa using hy))
    filter_upwards [hu 0 le_rfl,hh] with n h₁ h₂
    rw [growth_zero,add_zero] at h₁
    exact h₁.trans_lt h₂

#print axioms pin_height
end KiwiLean.R552.Window
