import KiwiLean.R404.TriangularEuclideanDisk
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The cosine transform of conformal-radius loss

The square-root cut is immaterial: wherever the principal root is
discontinuous we may take the root of the negative argument and
multiply by i. The cosine is even, so these two charts agree. On the
strip used for inversion there is just one denominator zero, at
minus the triangular one-arm exponent.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex
open scoped Real
noncomputable section

def pole : ℂ := -(armExponent : ℂ)
def radicand (s : ℂ) : ℂ := ((1/9 : ℝ) : ℂ) - ((4/3 : ℝ) : ℂ) * s
def branch (z : ℂ) : ℂ := cos (π * z.sqrt)
def denom (s : ℂ) : ℂ := 2 * branch (radicand s)
def transform (s : ℂ) : ℂ := (denom s)⁻¹

theorem pole_eq : pole = -5/48 := by unfold pole armExponent;push_cast;ring

theorem radicand_re (s : ℂ) : (radicand s).re = 1/9 - (4/3)*s.re := by simp [radicand]

theorem radicand_im (s : ℂ) : (radicand s).im = -(4/3)*s.im := by simp [radicand]

theorem root_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt,← cpow_mul_nat]
  norm_num

theorem branch_flip (z : ℂ) : branch z = cos (π * (I * (-z).sqrt)) := by
  have sq : z.sqrt ^ 2 = (I * (-z).sqrt) ^ 2 := by rw [mul_pow,I_sq,root_sq,root_sq];ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · rw [branch,h]
  · rw [branch,h,mul_neg,cos_neg]

theorem branch_differentiable {z : ℂ} (nz : z ≠ 0) : DifferentiableAt ℂ branch z := by
  by_cases slit : z ∈ slitPlane
  · exact ((differentiableAt_sqrt slit).const_mul (π:ℂ)).ccos
  have neg : -z ∈ slitPlane := by
    change ¬ (0 < z.re ∨ z.im ≠ 0) at slit
    push Not at slit
    have ne : z.re ≠ 0 := fun h => nz (Complex.ext h slit.2)
    exact Or.inl (by rw [neg_re];exact neg_pos.mpr (lt_of_le_of_ne slit.1 ne))
  rw [show branch = fun x => cos (π * (I * (-x).sqrt)) from funext branch_flip]
  have d := (differentiableAt_sqrt neg).comp z (differentiableAt_id.neg)
  exact ((d.const_mul I).const_mul (π:ℂ)).ccos

theorem branch_continuous : Continuous branch := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have h := continuousAt_sqrt (z := 0) (Or.inl (by simp))
    exact Complex.continuous_cos.continuousAt.comp (h.const_mul (π:ℂ))
  · exact (branch_differentiable hz).continuousAt

theorem radicand_differentiable : Differentiable ℂ radicand := by unfold radicand;fun_prop

theorem denom_continuous : Continuous denom :=
  continuous_const.mul (branch_continuous.comp radicand_differentiable.continuous)

theorem denom_differentiable {s : ℂ} (ne : s ≠ 1/12) : DifferentiableAt ℂ denom s := by
  have nz : radicand s ≠ 0 := by
    intro hz
    unfold radicand at hz
    push_cast at hz
    apply ne
    linear_combination -(3/4) * hz
  exact ((branch_differentiable nz).comp s (radicand_differentiable s)).const_mul 2

theorem radicand_pole : radicand pole = 1/4 := by rw [pole_eq,radicand];push_cast;ring

theorem sqrt_quarter : (1/4 : ℂ).sqrt = 1/2 := by
  have p : (1/4:ℂ) = ((1/4:ℝ) : ℂ) := by norm_num
  rw [p,sqrt_eq_real_add_ite]
  have q : Real.sqrt (1/4) = 1/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
    norm_num
  norm_num [Complex.norm_real,Real.norm_eq_abs,q]

theorem denom_pole : denom pole = 0 := by
  rw [denom,radicand_pole,branch,sqrt_quarter,← mul_div_assoc,mul_one,Complex.cos_pi_div_two,mul_zero]

theorem denom_zero {s : ℂ} (lo : -1 ≤ s.re) (zero : denom s = 0) : s = pole := by
  have z : cos (π * (radicand s).sqrt) = 0 := (mul_eq_zero.mp zero).resolve_left (by norm_num)
  obtain ⟨j,hj⟩ := Complex.cos_eq_zero_iff.mp z
  have eq : (radicand s).sqrt = (2 * j + 1)/2 := by
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hj]
    ring
  have sq := congrArg (fun z : ℂ => z^2) eq
  rw [root_sq] at sq
  have real : radicand s = ((((2*(j:ℝ)+1)/2)^2 : ℝ) : ℂ) := by push_cast;exact sq
  have e := congrArg Complex.re real
  rw [radicand_re,ofReal_re] at e
  have k : j = 0 ∨ j = -1 := by
    by_contra no
    have split : j ≤ -2 ∨ 1 ≤ j := by omega
    rcases split with neg|pos
    · have h : (j : ℝ) ≤ -2 := by exact_mod_cast neg
      nlinarith
    · have h : (1:ℝ) ≤ j := by exact_mod_cast pos
      nlinarith
  have q : radicand s = 1/4 := by rcases k with rfl|rfl <;> norm_num at sq ⊢ <;> exact sq
  rw [pole_eq]
  unfold radicand at q
  push_cast at q
  linear_combination -(3/4)*q

end
end KiwiLean.R398.Arm.Transform
