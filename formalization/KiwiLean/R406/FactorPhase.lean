import KiwiLean.R406.FactorPolar
import KiwiLean.R406.FactorOrigin
import KiwiLean.R406.FactorRays

/-! Continuous determination of the argument of the rotated product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

def angleSum (E : ℕ → ℝ) (t : ℝ) := ∑' i, phase (t / E i)

omit h in
theorem phase_product (t : ℝ) : g (conj ω * t) / g 0 =
    ↑‖g (conj ω * t) / g 0‖ * Complex.exp (↑(angleSum E t) * Complex.I) := by
  have B := P.prod (conj ω * t)
  have L := Complex.hasSum_ofReal.mpr (phase_summable P.pos P.summable t).hasSum
  have M := (L.mul_right Complex.I).cexp
  have N := B.norm.map Complex.ofRealHom Complex.continuous_ofReal
  apply B.unique
  refine (N.mul M).congr_fun fun i => ?_
  simp only [Function.comp_apply,Complex.ofRealHom_eq_coe]
  simpa [mul_div_assoc] using (single_polar (t/E i))

theorem rotated (t : ℝ) : g (conj ω * t) =
    -(↑‖g (conj ω * t)‖) * Complex.exp (↑(angleSum E t) * Complex.I) := by
  have eq := P.phase_product t
  let c := (1 + Real.sqrt 5)/2
  have cp : 0 < c := by unfold c; positivity
  have e : g 0 = -(c:ℂ) := by rw [P.origin_value h]; simp [c]; ring
  rw [norm_div,e,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp,
    Complex.ofReal_div ‖g (conj ω * t)‖ c,div_eq_iff (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr cp.ne'))] at eq
  refine eq.trans ?_
  field_simp [Complex.ofReal_ne_zero.mpr cp.ne']

end PositiveProduct
end KiwiLean.R406
