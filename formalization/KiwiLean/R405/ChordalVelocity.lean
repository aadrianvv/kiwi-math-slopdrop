import KiwiLean.R405.ActualChordalCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

namespace KiwiLean.R405
open Complex
open scoped RealInnerProductSpace
noncomputable section

/-- A direct global bound on the derivative of the literal compact chordal
read, with the original finite-chart velocity, without requiring an
isometric spherical coordinate choice. -/
theorem chordal_velocity_bound {f:ℝ→ℂ} {v:ℂ} {t:ℝ}
    (h:HasDerivAt f v t) :
    ∃ V:ℂ×ℝ,HasDerivAt (fun s=>chordalFinite (f s)) V t ∧
      ‖V‖≤(6/(1+normSq (f t)))*‖v‖ := by
  let z := f t
  let d := 1+normSq z
  let D := 2*⟪z,v⟫
  have dp : 0<d := by dsimp [d];linarith [normSq_nonneg z]
  have zD : ‖z‖^2≤d := by rw [←Complex.normSq_eq_norm_sq];dsimp [d];linarith
  have zD' : 2*‖z‖≤d := by dsimp [d]; rw [Complex.normSq_eq_norm_sq]; nlinarith [sq_nonneg (‖z‖-1)]
  have DN : |D|≤2*‖z‖*‖v‖ := by
    unfold D
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by norm_num)
  have NS : HasDerivAt (fun s=>normSq (f s)) D t := by
    simpa [D,z,Complex.normSq_eq_norm_sq,real_inner_comm] using h.norm_sq
  have HS : HasDerivAt (fun s=>1+normSq (f s)) D t := NS.const_add 1
  have HA : HasDerivAt (fun s=>2/(1+normSq (f s))) (-2*D/d^2) t := by
    apply ((hasDerivAt_const t (2:ℝ)).div HS dp.ne').congr_deriv
    ring
  have H1 := HA.smul h
  have H2 : HasDerivAt (fun s=>1-(2/(1+normSq (f s)))) (2*D/d^2) t := by
    have Htmp : HasDerivAt (fun s=>1-(2/(1+normSq (f s)))) (-(-2*D/d^2)) t :=
      HasDerivAt.const_sub 1 HA
    exact Htmp.congr_deriv (by ring)
  have H2' : HasDerivAt (fun s=>(normSq (f s)-1)/(1+normSq (f s))) (2*D/d^2) t := by
    have eq : (fun s=>1-(2/(1+normSq (f s)))) = (fun s=>(normSq (f s)-1)/(1+normSq (f s))) := by
      funext s
      have q : 0<1+normSq (f s) := by linarith [normSq_nonneg (f s)]
      field_simp [q.ne']; ring
    rw [←eq]
    exact H2
  let V : ℂ×ℝ := ((2/d) • v + (-2*D/d^2) • z,2*D/d^2)
  have HV : HasDerivAt (fun s=>chordalFinite (f s)) V t := H1.prodMk H2'
  refine ⟨V,HV,?_⟩
  have c1 : |2*D/d^2|≤4*‖z‖*‖v‖/d^2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos (sq_pos_of_pos dp)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg d)
    linarith [DN]
  have c2 : |(-2)*D/d^2|=|2*D/d^2| := by rw [neg_mul,neg_div,abs_neg]
  have B1 : ‖V.1‖≤(6/d)*‖v‖ := by
    change ‖(2/d:ℝ) • v + (-2*D/d^2) • z‖≤_
    calc
      _ ≤ ‖(2/d:ℝ) • v‖ + ‖(-2*D/d^2) • z‖ := norm_add_le _ _
      _ ≤ (2/d)*‖v‖ + (4*‖z‖*‖v‖/d^2)*‖z‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (by positivity:0≤2/d),c2]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right c1 (norm_nonneg z))
      _ ≤ (6/d)*‖v‖ := by
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos dp)).mp
        field_simp [dp.ne']
        nlinarith [mul_le_mul_of_nonneg_right zD (norm_nonneg v)]
  have B2 : ‖V.2‖≤(6/d)*‖v‖ := by
    change |2*D/d^2|≤_
    refine c1.trans ?_
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos dp)).mp
    field_simp [dp.ne']
    nlinarith [mul_le_mul_of_nonneg_right zD' (norm_nonneg v),mul_nonneg dp.le (norm_nonneg v)]
  exact (norm_prod_le_iff).mpr ⟨B1,B2⟩

#print axioms chordal_velocity_bound
end
end KiwiLean.R405
