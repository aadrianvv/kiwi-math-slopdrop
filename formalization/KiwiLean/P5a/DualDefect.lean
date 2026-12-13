import KiwiLean.P5a.DualBlock

/-! Quadratic Bellman estimate for a single forward block. Applying
it twice and commuting one block against the free convolution charges
both losses at the free endpoint concentration scale. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory
noncomputable section

structure Moments (μ : Measure ℝ) : Prop where
  first : Integrable (fun y ↦ y) μ
  second : Integrable (fun y ↦ y^2) μ
  mean : (∫ y, y ∂μ) = 0

def cost (μ : Measure ℝ) (K : ℝ) := (∫ y, y^2 ∂μ) + K * (∫ y, |y| ∂μ)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {q f : ℝ → ℝ} {K L C : ℝ}

theorem cost_nonneg (μ : Measure ℝ) (hk : 0 ≤ K) : 0 ≤ cost μ K :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hk (integral_nonneg fun _ ↦ abs_nonneg _))

theorem Moments.penalty (h : Moments μ) (x K c : ℝ) :
    Integrable (fun y ↦ (x+y)^2+c+K*|y|) μ ∧
    (∫ y, (x+y)^2+c+K*|y| ∂μ) = x^2+c+cost μ K := by
  have he : (fun y : ℝ ↦ (x+y)^2+c+K*|y|) =
      fun y ↦ ((x^2+c)+(2*x)*y)+y^2+K*|y| := by funext y; ring
  have h₁ : Integrable (fun y ↦ x^2+c+(2*x)*y) μ :=
    (integrable_const (x^2+c) (μ := μ)).add (h.first.const_mul (2*x))
  have h₃ : Integrable (fun y ↦ x^2+c+(2*x)*y+y^2) μ := h₁.add h.second
  have h₂ := h.first.abs.const_mul K
  rw [he]
  refine ⟨h₃.add h₂,?_⟩
  rw [integral_add h₃ h₂,integral_add h₁ h.second,
    integral_add (integrable_const _) (h.first.const_mul _),
    integral_const_mul,integral_const_mul,h.mean]
  simp [cost,add_assoc]

theorem free_cap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : Test f)
    (hc : ∀ z, f z ≤ C) (n : ℕ) (z : ℝ) : free μ n f z ≤ C := by
  induction n generalizing z with
  | zero => exact hc z
  | succ n ih =>
    rw [free]
    exact (integral_mono (((hf.steps μ n).shift z).int)
      (integrable_const C) (fun y ↦ ih (z+y))).trans_eq (by simp)

theorem block_loss (h : Moments μ) (hq : Test q) (hf : Test f)
    (hL : 0 < L) (hk : 0 ≤ K) (hpay : ∀ y, (1-q y)*L^2 ≤ K*|y|)
    (hc : ∀ z, f z ≤ C) (n : ℕ) (x z : ℝ) :
    free μ n f z ≤ tight μ q L n f x z + C/L^2 * (x^2+n*cost μ K) := by
  have hC := (hf.2 0).1.trans (hc 0)
  have hc' := cost_nonneg μ hk
  have hp : 0 ≤ C/L^2 := by positivity
  have outside (n : ℕ) (x : ℝ) (hx : ¬ |x| < L) :
      C ≤ C/L^2 * (x^2+n*cost μ K) := by
    have hu := pow_le_pow_left₀ hL.le (not_lt.mp hx) 2
    rw [sq_abs] at hu
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_right (by positivity))) hC
  induction n generalizing x z with
  | zero =>
    rw [free,tight]
    split
    · exact le_add_of_nonneg_right (by positivity)
    next hx => rw [zero_add]; exact (hc z).trans (outside 0 x hx)
  | succ n ih =>
    by_cases hx : |x| < L
    · obtain ⟨hi,he⟩ := h.penalty x K (n*cost μ K)
      have hh := hq.mul (tight_next μ hq hf L n x z)
      have hm (y : ℝ) :
          free μ n f (z+y) ≤ q y * tight μ q L n f (x+y) (z+y) +
            C/L^2 * ((x+y)^2+n*cost μ K+K*|y|) := by
        have hp' : (1-q y) * tight μ q L n f (x+y) (z+y) ≤ C/L^2 * (K*|y|) := by
          refine (mul_le_mul_of_nonneg_left ((tight_bounds μ hq hf L n _ _).2.trans
            (free_cap μ hf hc n _)) (sub_nonneg.mpr (hq.2 y).2)).trans ?_
          rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
          linarith only [mul_le_mul_of_nonneg_left (hpay y) hC]
        linarith only [ih (x+y) (z+y),hp']
      have hb := integral_mono ((hf.steps μ n).shift z).int
        (hh.int.add (hi.const_mul (C/L^2))) hm
      rw [integral_add' hh.int (hi.const_mul _),integral_const_mul,he] at hb
      rw [tight,ite_eq_left hx,free,Nat.cast_succ]
      exact hb.trans_eq (by ring)
    · rw [tight,ite_eq_right hx,zero_add]
      exact (free_cap μ hf hc _ _).trans (outside _ x hx)

theorem safe_loss (h : Moments μ) (hq : Test q) (hf : Test f)
    (hL : 0 < L) (hk : 0 ≤ K) (hpay : ∀ y, (1-q y)*L^2 ≤ K*|y|)
    (hc : ∀ z, f z ≤ C) (n : ℕ) (z : ℝ) :
    free μ n f z ≤ safe μ q L n f z + C/L^2 * (n*cost μ K) := by
  simpa [safe] using block_loss h hq hf hL hk hpay hc n 0 z

theorem two_blocks (h : Moments μ) (hq : Test q) (hf : Test f)
    (hL : 0 < L) (hk : 0 ≤ K) (hpay : ∀ y, (1-q y)*L^2 ≤ K*|y|)
    (n : ℕ) (hc : ∀ z, free μ n f z ≤ C) (z : ℝ) :
    free μ (n+n) f z ≤ safe μ q L n (safe μ q L n f) z +
      2 * (C/L^2 * (n*cost μ K)) := by
  have h₁ := safe_loss h hq (hf.steps μ n) hL hk hpay hc n z
  rw [commute μ hq hf L n n] at h₁
  have hs : Test (safe μ q L n f) := tight_test μ hq hf L n 0
  have h₂ := safe_loss h hq hs hL hk hpay (fun x ↦ (tight_bounds μ hq hf L n 0 x).2.trans
    (hc x)) n z
  rw [free_add]
  linarith only [h₁,h₂]

#print axioms block_loss
#print axioms two_blocks
end
end KiwiLean.P5a.Crossing.Dual.Local
