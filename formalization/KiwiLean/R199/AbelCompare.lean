import Mathlib.NumberTheory.AbelSummation

/-!
# Comparing summatory functions against smooth models

A discrepancy δ between two cumulative functions costs at most
2δ f(a) on (a,b] when tested against a nonnegative decreasing C¹
function f. We apply this twice, first to obtain the reciprocal prime
estimate and then to evaluate its second convolution.
-/

namespace KiwiLean.R199.Mertens

open Finset MeasureTheory
noncomputable section

def cum (c : ℕ → ℝ) (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, c n

theorem abel_compare (c : ℕ → ℝ) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f g g' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf' : ContinuousOn (deriv f) (Set.Icc a b))
    (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc a b))
    (h : ∀ t ∈ Set.Icc a b, |cum c t - g t| ≤ δ) :
    |(∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - ∫ x in a..b, f x * g' x| ≤ 2*δ*f a := by
  have cf : ContinuousOn f (Set.Icc a b) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Set.Icc a b) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have fi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf'.integrableOn_Icc
  have i₁ : IntervalIntegrable (fun t => deriv f t * cum c t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc c ha hf'.integrableOn_Icc)
  have i₂ : IntervalIntegrable (fun t => deriv f t * g t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf'.mul cg).integrableOn_Icc
  have i₃ : IntervalIntegrable (fun t => f t * g' t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (cf.mul hg').integrableOn_Icc
  have ftc : ∫ t in a..b, deriv f t = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ fi
    rw [Set.uIcc_of_le hab]
    exact fun x hx => (hf x hx).hasDerivAt
  have parts : (∫ t in a..b, deriv f t * g t) + (∫ t in a..b, f t * g' t) =
      f b * g b - f a * g a := by
    rw [← intervalIntegral.integral_add i₂ i₃]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f t * g t) ?_ (i₂.add i₃)
    rw [Set.uIcc_of_le hab]
    exact fun x hx => (hf x hx).hasDerivAt.mul (hg x hx)
  have abel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hf'.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at abel
  change _ = f b * cum c b - f a * cum c a - ∫ t in a..b, deriv f t * cum c t at abel
  have err : |(∫ t in a..b, deriv f t * cum c t) - (∫ t in a..b, deriv f t * g t)| ≤
      (f a - f b)*δ := by
    rw [← intervalIntegral.integral_sub i₁ i₂]
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    have rhs : (∫ t in a..b, deriv f t * (-δ)) = (f a - f b) * δ := by
      rw [intervalIntegral.integral_mul_const,ftc]
      ring
    rw [← rhs]
    apply intervalIntegral.integral_mono_on hab (i₁.sub i₂).abs (fi.mul_const _)
    intro x hx
    rw [← mul_sub,abs_mul,abs_of_nonpos (hdec x hx),mul_neg,← neg_mul]
    exact mul_le_mul_of_nonneg_left (h x hx) (neg_nonneg.mpr (hdec x hx))
  have bd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x*cum c x - f x*g x| ≤ f x*δ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hf0 x hx)]
    exact mul_le_mul_of_nonneg_left (h x hx) (hf0 x hx)
  obtain ⟨alo,ahi⟩ := abs_le.mp (bd a ⟨le_rfl,hab⟩)
  obtain ⟨blo,bhi⟩ := abs_le.mp (bd b ⟨hab,le_rfl⟩)
  obtain ⟨elo,ehi⟩ := abs_le.mp err
  rw [abs_le]
  constructor <;> linarith

end
end KiwiLean.R199.Mertens
