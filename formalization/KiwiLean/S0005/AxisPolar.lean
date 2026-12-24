import KiwiLean.S0005.Axis
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The radial lifts for a scalar angular observation

Along a line the derivatives of the normalized direction are bounded
after removing one factor of the inverse radius per derivative. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory
open scoped RealInnerProductSpace
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def proj (e z : E) := ⟪z,e⟫ / ‖z‖
def val (e : E) (i : Mode) (z : E) : ℂ :=
  (‖z‖:ℂ) ^ (2*i.p) * wave i.k (proj e z)

theorem proj_bound (e z : E) : |proj e z| ≤ ‖e‖ := by
  by_cases nz : z = 0
  · simp [nz,proj]
  rw [proj,abs_div,abs_norm,div_le_iff₀ (norm_pos_iff.mpr nz),mul_comm]
  exact abs_real_inner_le_norm _ _

def tangent (e v z : E) : ℝ := ⟪v,e⟫ - proj e z * proj v z

def linear (e : E) (i : Mode) (v z : E) : ℂ :=
  (order i:ℂ) * proj v z + ((i.k:ℂ)*Complex.I)*tangent e v z

def first (e : E) (i : Mode) (v z : E) : ℂ :=
  (‖z‖:ℂ) ^ (2*i.p+1) * wave i.k (proj e z) * linear e i v z

variable {f : ℝ → E} {v : E} {t : ℝ}

theorem radius_deriv (h : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (proj v (f t)) t := by
  have a := h.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))
  simp only [Real.sqrt_sq (norm_nonneg _)] at a
  convert a using 1
  unfold proj
  rw [mul_div_mul_left _ _ (two_ne_zero' ℝ)]

theorem proj_deriv (e : E) (h : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun s => proj e (f s)) (tangent e v (f t) / ‖f t‖) t := by
  have a := (h.inner ℝ (hasDerivAt_const t e)).div (radius_deriv h nz)
    (norm_ne_zero_iff.mpr nz)
  simp only [inner_zero_right,zero_add] at a
  convert a using 1 <;> try rfl
  unfold tangent proj
  have nr := norm_ne_zero_iff.mpr nz
  field_simp

theorem wave_deriv (e : E) (k : ℤ) (h : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun s => wave k (proj e (f s)))
      (wave k (proj e (f t)) * ((k:ℂ)*Complex.I) * (tangent e v (f t):ℂ) / ‖f t‖) t := by
  have a := (((proj_deriv e h nz).ofReal_comp.const_mul (k:ℂ)).mul_const Complex.I).cexp
  convert a using 1 <;> try rfl
  rw [Complex.ofReal_div]
  unfold wave
  ring

theorem first_deriv (e : E) (i : Mode) (h : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun s => val e i.up (f s)) (first e i v (f t)) t := by
  have a := ((radius_deriv h nz).ofReal_comp.pow (2*i.p+2)).mul (wave_deriv e i.k h nz)
  rw [show (fun s => val e i.up (f s)) =
      (fun s => (‖f s‖:ℂ)^(2*i.p+2)) * (fun s => wave i.k (proj e (f s))) by
    funext s; simp [val,Mode.up,Nat.mul_add]]
  convert a using 1
  have nr : (‖f t‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  unfold first linear order
  simp only [Pi.pow_apply,show 2*i.p+2-1=2*i.p+1 by omega]
  push_cast
  field_simp
  ring

#print axioms first_deriv
end KiwiLean.S0005.Axis.Polar
