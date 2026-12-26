import KiwiLean.S0003.GreenRadialDerivatives
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace KiwiLean.S0003
open scoped RealInnerProductSpace BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trace of the true second derivative, at any nonzero physical point. -/
theorem radial_actual_laplacian {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ E)
    (x : E) (p : ℝ) (hx : x ≠ 0) :
    ∑ i, fderiv ℝ (fun z : E => fderiv ℝ (fun y : E => ‖y‖^p) z (e i)) x (e i)
      = p*(p+(d:ℝ)-2)*‖x‖^(p-2) := by
  have H (i : Fin d) := congrArg (fun L : E →L[ℝ] ℝ => L (e i))
    (radial_true_hessian_read x (e i) p hx).fderiv
  have H' (i : Fin d) : fderiv ℝ (fun z : E => fderiv ℝ (fun y : E => ‖y‖^p) z (e i)) x (e i) =
      p*‖x‖^(p-2)+p*(p-2)*‖x‖^(p-4)*⟪x,e i⟫^2 := by
    rw [H i]
    simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
    rw [real_inner_self_eq_norm_sq,e.orthonormal.1 i]
    norm_num
    ring
  simp_rw [H']
  rw [Finset.sum_add_distrib]
  have ES : (∑ i : Fin d, p*(p-2)*‖x‖^(p-4)*⟪x,e i⟫^2) =
      (p*(p-2)*‖x‖^(p-4))*(∑ i : Fin d, ⟪x,e i⟫^2) := by rw [Finset.mul_sum]
  rw [ES,e.sum_sq_inner_left]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have P : ‖x‖^(p-4)*‖x‖^2 = ‖x‖^(p-2) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_add hp]
    congr 1
    norm_num
    ring
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  calc
    _ = (d:ℝ)*(p*‖x‖^(p-2))+p*(p-2)*(‖x‖^(p-4)*‖x‖^2) := by ring
    _ = _ := by rw [P]; ring

/-- The unregularized Newtonian function is genuinely harmonic off its pole. -/
theorem newtonian_actual_harmonic {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ E)
    (x : E) (hx : x ≠ 0) :
    ∑ i, fderiv ℝ (fun z : E => fderiv ℝ (fun y : E => ‖y‖^(2-(d:ℝ))) z (e i)) x (e i) = 0 := by
  rw [radial_actual_laplacian e x (2-(d:ℝ)) hx]
  ring

#print axioms radial_actual_laplacian
#print axioms newtonian_actual_harmonic
end
end KiwiLean.S0003
