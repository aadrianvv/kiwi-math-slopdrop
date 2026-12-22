import KiwiLean.S0001.MeetingSemigroup

open scoped Matrix Matrix.Norms.Operator
open Matrix

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second Gram derivative formula keeps the symmetric generator between
    the two heat factors. Taking a single diagonal entry therefore gives the
    pointwise-start density dissipation, even for nonnormal generators. -/
theorem heatGram_deriv_symPart (D S : Matrix ι ι ℝ)
    (hD : D + Dᵀ = S+S) (t : ℝ) :
    HasDerivAt (heatGram D) ((-2:ℝ) • (heat D t * S * heat Dᵀ t)) t := by
  have h := (heat_deriv_right D t).mul (heat_deriv_left Dᵀ t)
  have he : (heat D t * (-D)) * heat Dᵀ t + heat D t * ((-Dᵀ) * heat Dᵀ t) =
      (-2 : ℝ) • (heat D t * S * heat Dᵀ t) := by
    calc
      _ = heat D t * ((-D)+(-Dᵀ)) * heat Dᵀ t := by simp [mul_add,add_mul,Matrix.mul_assoc]
      _ = -(heat D t * (S+S) * heat Dᵀ t) := by rw [← neg_add,hD,mul_neg,neg_mul]
      _ = _ := by simp [mul_add,add_mul,neg_smul,two_smul]
  rw [he] at h
  convert h using 1 <;> rfl

/-- Derivative of the squared L² norm of a point-start density in orthonormal
    coordinates. `w` is the stationary mass of that start. -/
theorem heat_density_variance_deriv (D S : Matrix ι ι ℝ) (i : ι) (w : ℝ)
    (hD : D + Dᵀ = S+S) (t : ℝ) :
    HasDerivAt (fun u => heatGram D u i i / w)
      (-2 * (heat D t * S * (heat D t)ᵀ) i i / w) t := by
  have h := (matrixCoord i i).hasFDerivAt.comp_hasDerivAt t (heatGram_deriv_symPart D S hD t)
  change HasDerivAt (fun u => heatGram D u i i) ((-2 : ℝ) * (heat D t * S * heat Dᵀ t) i i) t at h
  rw [heat_transpose] at h
  exact h.div_const w

end KiwiLean.S0001
