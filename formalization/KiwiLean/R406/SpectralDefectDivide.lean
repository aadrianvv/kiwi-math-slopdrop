import KiwiLean.R406.SpectralDefectStep
import KiwiLean.R406.SpectralAngle

/-! Rotating the denominator by two steps separates all its zeros.
The two holomorphic quotients therefore glue to a single entire function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData

private lemma patch {A B P Q : ℂ → ℂ}
    (da : Differentiable ℂ A) (db : Differentiable ℂ B)
    (dp : Differentiable ℂ P) (dq : Differentiable ℂ Q)
    (e : ∀ z, A z * Q z = B z * P z) (sep : ∀ z, P z = 0 → Q z ≠ 0) :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ ∀ z, A z = U z * P z := by
  classical
  let U z := if P z = 0 then B z / Q z else A z / P z
  have K (z) (nz : Q z ≠ 0) : U z = B z / Q z := by
    unfold U
    split
    · rfl
    · exact (div_eq_div_iff (by assumption) nz).mpr (e z)
  refine ⟨U,fun z => ?_,fun z => ?_⟩
  · by_cases h : P z = 0
    · refine ((db z).div (dq z) (sep z h)).congr_of_eventuallyEq ?_
      filter_upwards [dq.continuous.continuousAt.eventually_ne (sep z h)] with x hx
      exact K x hx
    refine ((da z).div (dp z) h).congr_of_eventuallyEq ?_
    filter_upwards [dp.continuous.continuousAt.eventually_ne h] with x hx
    exact ite_eq_right hx
  by_cases h : P z = 0
  · have H := e z
    rw [h,mul_zero] at H ⊢
    exact (mul_eq_zero.mp H).resolve_right (sep z h)
  simp [U,h]

variable {f C : ℂ → ℂ} (S : SpectralData α (π/5) f C)
include S

lemma defect_diff : Differentiable ℂ (defect C) :=
  (((S.diff.comp (differentiable_id.const_mul _)).mul
    (S.diff.comp (differentiable_id.const_mul _))).sub_const _).sub S.diff

lemma root_separate {z u v : ℂ} (nu : ‖u‖=1) (nv : ‖v‖=1) (re : u.re < v.re)
    (h : f (u*z) = 0) : f (v*z) ≠ 0 := by
  intro e
  obtain ⟨x,p,H⟩ := S.positive _ h
  obtain ⟨y,q,K⟩ := S.positive _ e
  have E : x = y := by
    have d := congrArg norm H
    have c := congrArg norm K
    rw [norm_mul,nu,Complex.norm_real,norm_eq_abs,abs_of_pos p] at d
    rw [norm_mul,nv,Complex.norm_real,norm_eq_abs,abs_of_pos q] at c
    exact d.symm.trans c
  have N : z ≠ 0 := by
    intro hz
    rw [hz,mul_zero,S.origin] at h
    exact one_ne_zero h
  exact re.ne (congrArg Complex.re (mul_right_cancel₀ N (H.trans
    ((congrArg Complex.ofReal E).trans K.symm))))

lemma defect_divide :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ ∀ z,
      defect C z = U z * (f (rot (2*α)*z) * f (rot (-(2*α))*z)) := by
  let P z := f (rot (2*α)*z) * f (rot (-(2*α))*z)
  let Q z := rot α * (f z * f (rot (-α)*z))
  let B z := defect C (rot (2*α)*z)
  have dp : Differentiable ℂ P := (S.entire.comp (differentiable_id.const_mul _)).mul
    (S.entire.comp (differentiable_id.const_mul _))
  have dq : Differentiable ℂ Q := (S.entire.mul
    (S.entire.comp (differentiable_id.const_mul _))).const_mul _
  have db : Differentiable ℂ B := S.defect_diff.comp (differentiable_id.const_mul _)
  apply patch S.defect_diff db dp dq
  · intro z
    unfold B P Q
    rw [S.defect_double]
    ring
  intro z hz
  have L : cos (2*α) < cos α := cos_lt_cos_of_nonneg_of_le_pi α_pos.le
    (by linarith [α_lt]) (by linarith [α_pos])
  have M (u : ℂ) (nu : ‖u‖ = 1) (ru : u.re = cos (2*α)) (h : f (u*z) = 0) : Q z ≠ 0 := by
    have N := S.root_separate nu (norm_one : ‖(1:ℂ)‖=1)
      (by rw [ru,Complex.one_re];exact L.trans α_cos_lt) h
    rw [one_mul] at N
    exact mul_ne_zero (rot_nonzero _) (mul_ne_zero N (S.root_separate nu (norm_rot (-α))
      (by rw [ru,re_rot,cos_neg];exact L) h))
  rcases mul_eq_zero.mp hz with q|q
  · exact M _ (norm_rot _) (re_rot _) q
  exact M _ (norm_rot _) (by rw [re_rot,cos_neg]) q

end SpectralData
end KiwiLean.R406
