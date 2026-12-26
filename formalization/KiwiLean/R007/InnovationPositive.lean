import KiwiLean.R007.StandardPulse
import KiwiLean.P4a.ProjectedPositive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Every nonzero time has a nonsingular Gaussian transition despite
only one Brownian driver.  Its conditional covariance determinant is
(1-e⁻ᵗ)²-t²e⁻ᵗ, strictly positive by sinh(z)>z for z>0.  This is the
strict positivity input for the physical joint Gaussian density. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Matrix KiwiLean.P4a
open scoped Matrix

private theorem quadratic {a b d x y:ℝ} (htr:0<a+d) (hdet:0<a*d-b^2) (hn:x≠0 ∨ y≠0) :
    0<a*x^2+2*b*x*y+d*y^2 := by
  have ha : 0<a := by
    by_contra! h
    have H:=mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0≤d)
    nlinarith [sq_nonneg b]
  have h : 0 < (a*x+b*y)^2+(a*d-b^2)*y^2 := by
    by_cases hy:y=0
    · have hnx:=hn.resolve_right (by simp [hy])
      simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hnx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hy))
  exact pos_of_mul_pos_right (show 0<a*(a*x^2+2*b*x*y+d*y^2) by nlinarith only [h]) ha.le

theorem symm_two_pos {a b d:ℝ} (ht:0<a+d) (hd:0<a*d-b^2) :
    (!![a,b;b,d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro x hn
    have nz:x 0≠0 ∨ x 1≠0:=by
      by_contra! h
      apply hn
      funext i
      fin_cases i <;> simp [h]
    have K:=quadratic ht hd nz
    simpa [dotProduct,mulVec,Fin.sum_univ_two,mul_add,pow_two,add_mul] using
      (show 0<x 0*(a*x 0+b*x 1)+x 1*(b*x 0+d*x 1) by nlinarith only [K])

theorem gain_gap {z:ℝ} (hz:0<z) :
    2*z*exp (-z)<1-exp (-z)^2 := by
  have h:=Real.self_lt_sinh_iff.mpr hz
  rw [Real.sinh_eq] at h
  have H:=mul_lt_mul_of_pos_right h (exp_pos (-z))
  have p : exp z * exp (-z)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  nlinarith only [H,p]

theorem innovation_pos {t:ℝ} (ht:0<t) :
    (1-propagator t*(propagator t)ᵀ).PosDef := by
  let z:=t/2
  let a:=exp (-z)
  let A:=1-a^2*((1+z)^2+z^2)
  let B:=2*a^2*z^2
  let D:=1-a^2*((1-z)^2+z^2)
  have E : 1-propagator t*(propagator t)ᵀ = !![A,B;B,D] := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [propagator,A,B,D,z,a,neg_div] <;> ring
  rw [E]
  have hz:0<z:=by dsimp [z];positivity
  have ha:0<a:=exp_pos _
  have gap:2*z*a < 1-a^2:=gain_gap hz
  have sq : (2*z*a)^2 < (1-a^2)^2:=sq_lt_sq' (by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hz) ha]) gap
  apply symm_two_pos
  · dsimp [A,D]
    have d:0<1-a^2:=lt_trans (by positivity) gap
    have ed:(1-a^2)^2≤1-a^2:=by nlinarith [mul_nonneg d.le (sq_nonneg a)]
    nlinarith only [sq,ed,d]
  · have eq:A*D-B^2=(1-a^2)^2-(2*z*a)^2:=by dsimp [A,B,D];ring
    rw [eq]
    exact sub_pos.mpr sq

theorem endpoints_posDef {t:ℝ} (ht:0<t) : (joint (propagator t)).PosDef :=
  joint_posDef (innovation_pos ht)

#print axioms innovation_pos
#print axioms endpoints_posDef
end KiwiLean.R007.Gaussian
