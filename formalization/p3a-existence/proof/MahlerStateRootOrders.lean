import MahlerLeadingEigenvalue
import MahlerDigitReassembly
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical

/-- A nonzero state of minimum root order always exists in a finite
closed state system; zero states do not constrain the minimum. -/
theorem mahler_finite_state_root_orders {ι : Type*} [Finite ι] {β : ℕ} (hβ : 0 < β)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ζ^β = ζ) (hζint : IsIntegral ℤ ζ)
    (P : ι → ℤ[X]) (K : ℤ[X]) (δ : ι → Fin β → ι)
    (hP : ∃ i, P i ≠ 0)
    (hstep : ∀ i j, P (δ i j) = digitSectionPolynomial β j.val (P i * K)) :
    ∃ m : ℕ,
      (∀ i, P i ≠ 0 → m ≤ (Polynomial.map (algebraMap ℤ ℂ) (P i)).rootMultiplicity ζ) ∧
      (∃ i, P i ≠ 0 ∧ m = (Polynomial.map (algebraMap ℤ ℂ) (P i)).rootMultiplicity ζ) ∧
      IsIntegral ℤ ((Polynomial.map (algebraMap ℤ ℂ) K).eval ζ / (((β : ℂ) * ζ^(β-1))^m)) := by
  let f := algebraMap ℤ ℂ
  let Q (i : ι) := (P i).map f
  have hf : Function.Injective f := Int.cast_injective
  let J (m : ℕ) := ∃ i, P i ≠ 0 ∧ m = (Q i).rootMultiplicity ζ
  have hex : ∃ m, J m := by
    obtain ⟨i,hi⟩ := hP
    exact ⟨_,i,hi,rfl⟩
  let m := Nat.find hex
  have hm : J m := Nat.find_spec hex
  have hmin (i : ι) (hi : P i ≠ 0) : m ≤ (Q i).rootMultiplicity ζ :=
    Nat.find_min' hex ⟨i,hi,rfl⟩
  have hq0 (i : ι) (hi : P i ≠ 0) : Q i ≠ 0 := by
    intro he
    exact hi ((Polynomial.map_injective f hf) (by simpa using he))
  have hfac (i : ι) : ∃ T : ℂ[X], Q i = (Polynomial.X - Polynomial.C ζ)^m * T := by
    by_cases hi : P i = 0
    · exact ⟨0,by simp [Q,hi]⟩
    · exact (Polynomial.le_rootMultiplicity_iff (hq0 i hi)).mp (hmin i hi)
  choose T hT using hfac
  refine ⟨m,hmin,hm,?_⟩
  apply mahler_leading_eigenvalue hβ hζ0 hζ hζint Q T (K.map f) δ hT
  · obtain ⟨i,hi,he⟩ := hm
    refine ⟨i,?_⟩
    intro hzero
    have H := Polynomial.dvd_iff_isRoot.mpr hzero
    have hd : (Polynomial.X - Polynomial.C ζ)^(m+1) ∣ Q i := by
      rw [hT i,pow_succ]
      exact mul_dvd_mul_left _ H
    exact Polynomial.pow_rootMultiplicity_not_dvd (hq0 i hi) ζ (he ▸ hd)
  · intro i
    have H := polynomial_digit_reassembly hβ (P i * K)
    rw [←Fin.sum_univ_eq_sum_range] at H
    simp_rw [←hstep] at H
    have HH := congrArg (Polynomial.map f) H
    simp only [Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_X] at HH
    have hx (X₀ : ℤ[X]) : (Polynomial.expand ℤ β X₀).map f = Polynomial.expand ℂ β (X₀.map f) := by
      rw [Polynomial.expand_eq_comp_X_pow,Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X,
        ←Polynomial.expand_eq_comp_X_pow]
    simpa only [Q,hx] using HH

#print axioms mahler_finite_state_root_orders
end KiwiLean.P3a
