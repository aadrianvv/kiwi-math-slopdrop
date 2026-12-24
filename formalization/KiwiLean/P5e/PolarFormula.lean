import KiwiLean.P5e.PolarPower

/-! Classical polar identity in an arbitrary finite dimensional
real Hilbert space, with the dimension supplied by an orthonormal basis. -/
namespace KiwiLean.P5e.Cone.Mesh.Polar
open Filter Finset Real InnerProductSpace Laplacian
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {f : E → ℝ} {x : E}

theorem first_trace (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :
    (∑ i, inner ℝ (b i) x * first f (b i) x) = first f x x := by
  have hh := congrArg (fderiv ℝ f x) (b.sum_repr' x)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  exact hh

omit [InnerProductSpace ℝ E] in
private theorem power_shift (hx : x ≠ 0) (t : ℝ) :
    ‖x‖^t * ‖x‖^2 = ‖x‖^(t+2) := by
  rw [← Real.rpow_natCast,← Real.rpow_add (norm_pos_iff.mpr hx)]
  norm_num

theorem Angular.laplacian [FiniteDimensional ℝ E] (h : Angular f)
    (b : OrthonormalBasis ι ℝ E) (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) (q : ℝ) :
    Δ (lift q f) x = ‖x‖^(q-2) *
      (‖x‖^2 * Δ f x + q*(q+(Fintype.card ι:ℝ)-2)*f x) := by
  have ha := power_shift hx (q-2)
  have hb := power_shift hx (q-4)
  rw [show q-2+2=q by ring] at ha
  rw [show q-4+2=q-2 by ring] at hb
  rw [← sum_second b,← sum_second b]
  simp only [second_lift hx hf q,b.norm_eq_one,one_pow,mul_one,sum_add_distrib]
  rw [← mul_sum,← mul_sum,first_trace,h.radial (hf.differentiableAt (by simp)),
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,b.sum_sq_inner_right]
  rw [← ha,← hb]
  ring

#print axioms Angular.laplacian
end
end KiwiLean.P5e.Cone.Mesh.Polar
