import KiwiLean.R192.AtomicDeterminantIntegration
import KiwiLean.R192.StableTiltedFirstMoment

/-! # The actual tilted stable determinant formula for a finite atomic support -/

namespace KiwiLean.R192.StableAtomicTilt

open Matrix MeasureTheory
open KiwiLean.R192.AtomicDeterminantIntegration KiwiLean.R192.PositiveStableLaw
  KiwiLean.R192.StableTiltedFirstMoment
open scoped BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integral_stable_atomic_tilt (V : Matrix (Fin n) ι ℝ)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (∫ s : ι → ℝ, (∏ i, Real.exp (-(t i * s i))) * (weightedAtoms V s).det
      ∂Measure.pi (fun _ : ι => stableLaw α)) =
      Real.exp (-(∑ i, t i ^ α)) *
        (weightedAtoms V (fun i => α * t i ^ (α - 1))).det := by
  let u (i : ι) (v : ℝ) := Real.exp (-(t i * v))
  let w (i : ι) := α * t i ^ (α - 1)
  have hμ := (stableLaw_positive hα hα₁).mono (fun _ hx => hx.le)
  have hu (i : ι) : Integrable (u i) (stableLaw α) := by
    have meas : Measurable (u i) := by unfold u; fun_prop
    apply (integrable_const (1 : ℝ)).mono' meas.aestronglyMeasurable
    filter_upwards [hμ] with v hv
    unfold u
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (ht i).le hv))
  have huz (i : ι) : Integrable (fun v => u i v * v) (stableLaw α) := by
    have H := (dominated_laplace_derivative (stableLaw α) hμ (ht i)).1.neg
    change Integrable (fun v : ℝ => -(-v * Real.exp (-(t i * v)))) (stableLaw α) at H
    simpa only [u, neg_mul, neg_neg, mul_comm] using H
  have he := integral_weightedAtoms_tilt (fun _ : ι => stableLaw α) V (fun _ v => v) u hu huz
  change (∫ s : ι → ℝ, (∏ i, u i (s i)) * (weightedAtoms V s).det
    ∂Measure.pi (fun _ : ι => stableLaw α)) = _
  rw [he, weightedAtoms_det, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  have hinj : Function.Injective g := (Finset.mem_filter.mp hg).2
  rw [← mul_assoc]
  congr 1
  have p (i : ι) :
      (if i ∈ Finset.univ.image g then (∫ s, u i s * s ∂stableLaw α) else ∫ s, u i s ∂stableLaw α) =
      Real.exp (-(t i ^ α)) * (if i ∈ Finset.univ.image g then w i else 1) := by
    by_cases hi : i ∈ Finset.univ.image g
    · simp only [ite_eq_left hi, u, w]
      simp_rw [mul_comm (Real.exp _)]
      rw [stable_tilted_first_moment hα hα₁ (ht i)]
    · simp only [ite_eq_right hi, mul_one, u]
      exact stableLaw_laplace hα hα₁ (ht i).le
  simp_rw [p, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 1
  rw [← Finset.prod_filter, show Finset.univ.filter (fun i => i ∈ Finset.univ.image g) =
      Finset.univ.image g from by ext i; simp,
    Finset.prod_image (fun _ _ _ _ h => hinj h)]
  simp only [w, Finset.prod_mul_distrib]

end
end KiwiLean.R192.StableAtomicTilt
