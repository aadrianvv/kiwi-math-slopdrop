import KiwiLean.R398.ArmTransform
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removal at the branch point and the exact residue at -5/48

The divided difference of the denominator is nonzero throughout
the strip. Dividing by it removes the unique simple pole, with value
3/(8π) at that pole.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex
open scoped Real Topology
noncomputable section

def strip : Set ℂ := {s | -1 ≤ s.re ∧ s.re ≤ 1}
def residue : ℝ := 3/(8*π)
def regular (s : ℂ) : ℂ := (dslope denom pole s)⁻¹

theorem residue_pos : 0 < residue := by unfold residue;positivity

theorem pole_re : pole.re = -(5/48) := by simp [pole,armExponent]
theorem pole_im : pole.im = 0 := by simp [pole]

theorem pole_mem : strip ∈ 𝓝 pole := by
  have a : -1 < pole.re := by rw [pole_re];norm_num
  have b : pole.re < 1 := by rw [pole_re];norm_num
  exact continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds a b)

theorem denom_entire : Differentiable ℂ denom := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (1/12:ℂ)) Filter.univ_mem).mp
  exact ⟨fun _ h => (denom_differentiable h.2).differentiableWithinAt,denom_continuous.continuousAt⟩

theorem sqrt_deriv_quarter : HasDerivAt Complex.sqrt 1 (1/4:ℂ) := by
  have h := Complex.hasDerivAt_sqrt (z := 1/4) (Or.inl (by norm_num))
  apply h.congr_deriv
  rw [neg_div,Complex.cpow_neg,show (1/2:ℂ) = 2⁻¹ by ring]
  change ((1/4:ℂ).sqrt)⁻¹ / 2 = 1
  rw [sqrt_quarter]
  norm_num

theorem denom_deriv : HasDerivAt denom (8*π/3) pole := by
  have hr : HasDerivAt radicand (-4/3) pole := by
    refine (((hasDerivAt_id' pole).const_mul ((4/3:ℝ):ℂ)).const_sub ((1/9:ℝ):ℂ)).congr_deriv ?_
    push_cast
    ring
  have root : HasDerivAt Complex.sqrt 1 (radicand pole) := radicand_pole.symm ▸ sqrt_deriv_quarter
  have d := ((((root.comp pole hr).const_mul (π:ℂ)).ccos).const_mul (2:ℂ))
  apply d.congr_deriv
  simp only [Function.comp_apply,radicand_pole,sqrt_quarter,← mul_div_assoc,mul_one,
    Complex.sin_pi_div_two]
  ring

theorem regular_pole : regular pole = residue := by
  rw [regular,dslope_same,denom_deriv.deriv,residue]
  push_cast
  ring

theorem slope_ne {s : ℂ} (lo : -1 ≤ s.re) : dslope denom pole s ≠ 0 := by
  by_cases eq : s = pole
  · subst s
    rw [dslope_same,denom_deriv.deriv]
    exact div_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  rw [dslope_of_ne _ eq,slope_def_field,denom_pole,sub_zero]
  exact div_ne_zero (mt (denom_zero lo) eq) (sub_ne_zero.mpr eq)

theorem regular_differentiable : DifferentiableOn ℂ regular strip :=
  ((Complex.differentiableOn_dslope pole_mem).mpr denom_entire.differentiableOn).inv
    (fun _ hs => slope_ne hs.1)

theorem regular_eq {s : ℂ} (ne : s ≠ pole) : regular s = (s-pole) * transform s := by
  rw [regular,dslope_of_ne _ ne,slope_def_field,denom_pole,sub_zero,inv_div,div_eq_mul_inv,transform]

end
end KiwiLean.R398.Arm.Transform
