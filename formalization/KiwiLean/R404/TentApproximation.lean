import KiwiLean.R404.TentKernel

/-! A normalized tent average uniformly reconstructs a Lipschitz test
with error at most its Lipschitz constant times the tent radius. -/

open Filter MeasureTheory Set
open scoped Topology

namespace KiwiLean.R404

theorem tentKernel_nonneg (r x y : ℝ) : 0 ≤ tentKernel r x y :=
  div_nonneg (le_max_left ..) (sq_nonneg _)

theorem tentKernel_integrable (r x : ℝ) : Integrable (tentKernel r x) := by
  exact ((tent_lipschitz x r).continuous.integrable_of_hasCompactSupport
    (tent_compactSupport x r)).div_const _

theorem tentKernel_symm (r x y : ℝ) : tentKernel r x y = tentKernel r y x := by
  simp only [tentKernel,tent,dist_comm]

noncomputable def tentAverage (r : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, tentKernel r x y * φ y

theorem tentAverage_error {r : ℝ} (hr : 0 < r) {L : NNReal} {φ : ℝ → ℝ}
    (lip : LipschitzWith L φ) (x : ℝ) :
    |tentAverage r φ x - φ x| ≤ (L : ℝ) * r := by
  have intφ : Integrable (fun y => tentKernel r x y * φ y) := by
    have c := ((tent_lipschitz x r).continuous.div_const (r^2)).mul lip.continuous
    have s : HasCompactSupport (fun y => tentKernel r x y * φ y) :=
      by
        rw [show (fun y => tentKernel r x y * φ y) = (tent x r * (fun _ => (r^2)⁻¹)) * φ by
          funext y; simp [tentKernel,div_eq_mul_inv,Pi.mul_apply]]
        exact ((tent_compactSupport x r).mul_right.mul_right :
        HasCompactSupport (fun y => (tent x r y * (r^2)⁻¹) * φ y))
    exact c.integrable_of_hasCompactSupport s
  have int0 : Integrable (fun y => tentKernel r x y * φ x) :=
    (tentKernel_integrable r x).mul_const _
  have norm0 : (∫ y, tentKernel r x y * φ x) = φ x := by
    rw [integral_mul_const, tentKernel_integral x hr, one_mul]
  have target : |tentAverage r φ x - φ x| =
      ‖∫ y, tentKernel r x y * (φ y-φ x)‖ := by
    have e : (∫ y, tentKernel r x y * φ y) - (∫ y, tentKernel r x y * φ x) =
        ∫ y, tentKernel r x y * (φ y-φ x) := by
      rw [← integral_sub intφ int0]
      simp only [mul_sub]
    rw [Real.norm_eq_abs, ← e, norm0]
    rfl
  rw [target]
  have bound : ∀ y, ‖tentKernel r x y * (φ y-φ x)‖ ≤
      tentKernel r x y * ((L : ℝ)*r) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs (tentKernel r x y), abs_of_nonneg (tentKernel_nonneg _ _ _),
      Real.norm_eq_abs, ← Real.dist_eq]
    by_cases close : dist y x ≤ r
    · exact mul_le_mul_of_nonneg_left (lip.dist_le_mul_of_le close) (tentKernel_nonneg _ _ _)
    · simp [tentKernel,tent_eq_zero_of_far (le_of_not_ge close)]
  calc
    _ ≤ ∫ y, tentKernel r x y * ((L : ℝ)*r) :=
      norm_integral_le_of_norm_le ((tentKernel_integrable r x).mul_const _)
        (Eventually.of_forall bound)
    _ = _ := by rw [integral_mul_const,tentKernel_integral x hr,one_mul]

#print axioms tentAverage_error

end KiwiLean.R404
