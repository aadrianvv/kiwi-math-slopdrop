import KiwiLean.S0005.Mode
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! S0005. A directional derivative shifts angular frequency by one.
These identities hold away from the origin, which can be discarded
on almost every line in either coordinate direction. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open Complex
set_option autoImplicit false

def dir (z : ℂ) := z / (‖z‖ : ℂ)
def speed (a u : ℂ) := (a/u + star a * u) / 2

def grad (p : ℕ) (k : ℤ) (a z : ℂ) : ℂ :=
  ((p+1:ℂ)+k)/2 * a * harmonic p (k-1) z +
  ((p+1:ℂ)-k)/2 * star a * harmonic p (k+1) z

variable {f : ℝ → ℂ} {a : ℂ} {x : ℝ}

theorem radius_deriv (h : HasDerivAt f a x) (nz : f x ≠ 0) :
    HasDerivAt (fun t => (‖f t‖:ℂ)) (speed a (dir (f x))) x := by
  have E : (((2*inner ℝ (f x) a : ℝ)):ℂ) = a * star (f x) + star a * f x := by
    rw [Complex.inner]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have d := (h.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))).ofReal_comp
  simp only [Real.sqrt_sq (norm_nonneg _),ofReal_div,E,ofReal_mul,ofReal_ofNat] at d
  have ne : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  have e : star (f x) = (‖f x‖ : ℂ)^2/f x :=
    (eq_div_iff nz).mpr ((mul_comm ..).trans (Complex.mul_conj' _))
  convert d using 1
  unfold speed dir
  rw [e]
  field_simp

private theorem gradient_identity (p : ℕ) (k : ℤ) (z : ℂ) (nz : z ≠ 0) (a : ℂ) :
    let r : ℂ := ‖z‖
    let u := z/r
    let b := speed a u
    ((↑(p+1):ℂ)*r^(p+1-1)*b)*u^k + r^(p+1) *
      ((k:ℂ)*u^(k-1)*((a*r-z*b)/r^2)) = grad p k a z := by
  have nr : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  have nu := div_ne_zero nz nr
  dsimp only [speed,grad,harmonic]
  rw [zpow_sub₀ nu,zpow_add₀ nu,zpow_one,pow_succ]
  push_cast
  field_simp
  ring

theorem harmonic_deriv (p : ℕ) (k : ℤ) (h : HasDerivAt f a x) (nz : f x ≠ 0) :
    HasDerivAt (fun t => harmonic (p+1) k (f t)) (grad p k a (f x)) x := by
  have nr : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  have d := radius_deriv h nz
  have u := h.div d nr
  have D := (d.pow (p+1)).mul ((hasDerivAt_zpow k _ (.inl (div_ne_zero nz nr))).comp x u)
  rw [← gradient_identity p k _ nz]
  exact D

#print axioms harmonic_deriv
end KiwiLean.S0005.Heat
