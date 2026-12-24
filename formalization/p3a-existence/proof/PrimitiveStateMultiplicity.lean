import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic

namespace KiwiLean.P3a
open Polynomial

theorem integer_polynomial_vanishes_at_primitive {n : ℕ} (hn : 0 < n) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n) (P : ℤ[X])
    (hP : (P.map (algebraMap ℤ ℂ)).IsRoot ζ) :
    (P.map (algebraMap ℤ ℂ)).IsRoot η := by
  have H : aeval ζ P = 0 := by
    simpa only [Polynomial.aeval_def,Polynomial.IsRoot,Polynomial.eval_map] using hP
  have hd := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) H
  rw [←Polynomial.cyclotomic_eq_minpoly hζ hn] at hd
  have hr := Polynomial.map_dvd (algebraMap ℤ ℂ) hd
  rw [Polynomial.map_cyclotomic] at hr
  obtain ⟨R,hR⟩ := hr
  rw [hR, Polynomial.IsRoot,Polynomial.eval_mul,hη.isRoot_cyclotomic hn,zero_mul]

/-- The order at primitive roots of unity depends only on their common order,
not on the chosen root. This applies to every integral state multiplier. -/
theorem integer_polynomial_primitive_multiplicity {n : ℕ} (hn : 0 < n) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n) (P : ℤ[X]) :
    (P.map (algebraMap ℤ ℂ)).rootMultiplicity ζ =
      (P.map (algebraMap ℤ ℂ)).rootMultiplicity η := by
  let Q := P.map (algebraMap ℤ ℂ)
  change Q.rootMultiplicity ζ = Q.rootMultiplicity η
  by_cases hQ : Q = 0
  · simp [hQ]
  have hle {x y : ℂ} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
      Q.rootMultiplicity x ≤ Q.rootMultiplicity y := by
    by_contra! h
    have H := (lt_rootMultiplicity_iff_isRoot_iterate_derivative hQ).mp h
    have hh : Q.rootMultiplicity y < Q.rootMultiplicity y := by
      apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative hQ).mpr
      intro m hm
      have hh := H m hm
      rw [show Q = P.map (algebraMap ℤ ℂ) from rfl, iterate_derivative_map] at hh ⊢
      exact integer_polynomial_vanishes_at_primitive hn hx hy _ hh
    exact (lt_irrefl _) hh
  exact (hle hζ hη).antisymm (hle hη hζ)

#print axioms integer_polynomial_primitive_multiplicity
end KiwiLean.P3a
