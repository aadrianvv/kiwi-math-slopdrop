import DivisorPowerComposition
import Mathlib.RingTheory.PowerSeries.Inverse
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- Dividing by a polynomial with constant coefficient one cannot produce
new coefficient denominators. -/
theorem dvd_over_integers_of_normalized_complex_dvd {W Q : ℤ[X]} (hW : W.coeff 0 = 1)
    (h : W.map (algebraMap ℤ ℂ) ∣ Q.map (algebraMap ℤ ℂ)) : W ∣ Q := by
  obtain ⟨T,hT⟩ := h
  let f := algebraMap ℤ ℂ
  let Inv := PowerSeries.invOfUnit (W : PowerSeries ℤ) 1
  let Quot := Inv * (Q : PowerSeries ℤ)
  have hc : PowerSeries.constantCoeff (W : PowerSeries ℤ) = ↑(1 : ℤˣ) := by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] using hW
  have huv : Inv * (W : PowerSeries ℤ) = 1 := PowerSeries.invOfUnit_mul _ _ hc
  have hmap (V : ℤ[X]) : PowerSeries.map f (V : PowerSeries ℤ) = (V.map f : Polynomial ℂ) :=
    Polynomial.polynomial_map_coe.symm
  have hC : PowerSeries.map f Quot = (T : PowerSeries ℂ) := by
    rw [show Quot = Inv * (Q : PowerSeries ℤ) by rfl, map_mul, hmap Q, hT, Polynomial.coe_mul,
      ← mul_assoc, ← hmap W, ← map_mul, huv, map_one, one_mul]
  have hcoef (n : ℕ) : T.coeff n ∈ f.range := by
    refine ⟨PowerSeries.coeff n Quot, ?_⟩
    have H := congrArg (PowerSeries.coeff (R:=ℂ) n) hC
    simpa only [PowerSeries.coeff_map, Polynomial.coeff_coe] using H
  obtain ⟨T',hT'⟩ := (Polynomial.mem_map_range f).mpr hcoef
  have H := (Polynomial.map_injective f Int.cast_injective) (show Q.map f = (W*T').map f by
    rw [hT, Polynomial.map_mul]
    exact congrArg (W.map f * ·) hT'.symm)
  exact ⟨T',H⟩

#print axioms dvd_over_integers_of_normalized_complex_dvd
end KiwiLean.P3a
