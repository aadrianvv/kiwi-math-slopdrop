import NontorsionDivisorAssemble
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- Descend the product of reciprocal-normalized factors of a finite
Galois-invariant integral divisor to a polynomial over the integers. -/
theorem exists_Z_divisor_polynomial {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    [IsGalois ℚ K] (μ : K → ℕ) (hfinite : {a | μ a ≠ 0}.Finite)
    (hint : ∀ a, μ a ≠ 0 → IsIntegral ℤ a⁻¹)
    (hfix : ∀ a (σ : K ≃ₐ[ℚ] K), μ (σ a) = μ a) :
    ∃ U : ℤ[X], U.coeff 0 = 1 ∧ U.map (algebraMap ℤ K) =
      ∏ a ∈ hfinite.toFinset, (1 - C a⁻¹ * X) ^ μ a := by
  classical
  let S := hfinite.toFinset
  let V : K[X] := ∏ a ∈ S, (1 - C a⁻¹ * X) ^ μ a
  have hμ {a : K} : a ∈ S ↔ μ a ≠ 0 := hfinite.mem_toFinset
  have hvmap (σ : K ≃ₐ[ℚ] K) : V.map σ.toRingHom = V := by
    change (mapRingHom σ.toRingHom) (∏ a ∈ S, (1 - C a⁻¹ * X)^μ a) = V
    rw [map_prod]
    refine Finset.prod_nbij' σ σ.symm ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simpa only [hμ,hfix] using ha
    · intro a ha
      simpa only [hμ,hfix] using ha
    · intro a _
      exact σ.symm_apply_apply a
    · intro a _
      exact σ.apply_symm_apply a
    · intro a _
      change ((1 - C a⁻¹ * X)^μ a).map σ.toRingHom = _
      simp [hfix]
  let R := integralClosure ℤ K
  let Vint : R[X] := ∏ a : S,
    (1 - C (⟨(a : K)⁻¹, by exact hint a (hμ.mp a.2)⟩ : R) * X)^μ a
  have hVint : Vint.map R.val.toRingHom = V := by
    change (mapRingHom R.val.toRingHom) (∏ a : S, _) = V
    rw [map_prod]
    simp only [coe_mapRingHom, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, map_C, map_X, AlgHom.toRingHom_eq_coe]
    change (∏ x : S, (1 - C ((x : K)⁻¹) * X)^μ x) = V
    exact Finset.prod_coe_sort (s:=S) (f:=fun a : K => (1 - C a⁻¹ * X : K[X])^μ a)
  have hcoeff (n : ℕ) : V.coeff n ∈ (algebraMap ℤ K).range := by
    have H : IsIntegral ℤ (V.coeff n) := by
      rw [← hVint, coeff_map]
      exact (Vint.coeff n).2
    have hrat := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (V.coeff n)).mpr
      (fun σ => by
        have h := congrArg (fun p : K[X] => p.coeff n) (hvmap σ)
        rw [coeff_map] at h
        exact h)
    have hc : algebraMap ℚ K = Rat.castHom K := Subsingleton.elim _ _
    exact H.mem_range_ratCast_iff.mp (by rw [hc] at hrat; exact hrat)
  obtain ⟨U,hU⟩ := (Polynomial.mem_map_range (algebraMap ℤ K) (p:=V)).mpr hcoeff
  change U.map (algebraMap ℤ K) = V at hU
  have hu0 := congrArg (fun p : K[X] => p.eval 0) hU
  have hV0 : V.eval 0 = 1 := by
    change (evalRingHom (0 : K)) (∏ a ∈ S, (1 - C a⁻¹ * X)^μ a) = 1
    rw [map_prod]
    simp
  rw [hV0, ← coeff_zero_eq_eval_zero, coeff_map] at hu0
  refine ⟨U, ?_, hU⟩
  exact (show Function.Injective (algebraMap ℤ K) from Int.cast_injective) (by rwa [map_one])

#print axioms exists_Z_divisor_polynomial
end KiwiLean.P3a
