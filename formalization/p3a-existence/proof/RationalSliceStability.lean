import PolynomialOpenSet
import SliceBezout
import Mathlib.Topology.Algebra.MvPolynomial
namespace KiwiLean.P3a
open Polynomial Filter
open scoped Topology BigOperators

noncomputable def specializeRationalSlice {σ : Type*} (P : (MvPolynomial σ ℚ)[X])
    (t : σ→ℂ) : ℂ[X] := P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) t)

theorem rationalMvEvaluation_continuous {σ : Type*} (P : MvPolynomial σ ℚ) :
    Continuous (fun t : σ→ℂ => MvPolynomial.eval₂ (algebraMap ℚ ℂ) t P) := by
  simp_rw [MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem specializeRationalSlice_eval_continuous {σ : Type*} (P : (MvPolynomial σ ℚ)[X])
    (z : ℂ) : Continuous (fun t : σ→ℂ => (specializeRationalSlice P t).eval z) := by
  simp only [specializeRationalSlice,eval_map,eval₂_eq_sum,Polynomial.sum_def]
  apply continuous_finsetSum
  intro n _
  exact (rationalMvEvaluation_continuous (P.coeff n)).mul continuous_const

/-- A primitive irreducible rational slice with constant nonzero
leading coefficient cannot have a zero whose entire puncture-free
neighborhood forces it also to be a numerator zero. -/
theorem rational_slice_zero_free {σ : Type*} (P Q : (MvPolynomial σ ℚ)[X])
    (hp : P.IsPrimitive) (hi : Irreducible P) (hnd : ¬P∣Q)
    (lc : ℚ) (hlc : lc≠0) (hP : P.leadingCoeff=MvPolynomial.C lc)
    (t₀ : σ→ℂ) (z : ℂ) (ε : ℝ) (hε : 0<ε)
    (hshared : ∀ᶠ t in nhds t₀, ∀ a, ‖z-a‖<ε →
      (specializeRationalSlice P t).IsRoot a → (specializeRationalSlice Q t).IsRoot a) :
    ¬(specializeRationalSlice P t₀).IsRoot z := by
  classical
  let R := MvPolynomial σ ℚ
  let K := FractionRing R
  obtain ⟨A,B,J,hJ,hbez⟩ := polynomial_clear_primitive_bezout (K:=K) P Q hp hi hnd
  let Jc := MvPolynomial.map (algebraMap ℚ ℂ) J
  have hJc : Jc≠0 := by
    simpa only [map_zero,Jc] using (MvPolynomial.map_injective (algebraMap ℚ ℂ) (FaithfulSMul.algebraMap_injective ℚ ℂ)).ne hJ
  have hlcn (t : σ→ℂ) : MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) t P.leadingCoeff ≠ 0 := by
    rw [hP,MvPolynomial.eval₂Hom_C]
    exact fun he => hlc ((FaithfulSMul.algebraMap_injective ℚ ℂ) (he.trans (map_zero _).symm))
  have hlead (t : σ→ℂ) : (specializeRationalSlice P t).leadingCoeff = (lc:ℂ) := by
    rw [specializeRationalSlice,leadingCoeff_map_of_leadingCoeff_ne_zero _ (hlcn t),
      hP,MvPolynomial.eval₂Hom_C]
    rfl
  apply no_open_family_common_root_with_bezout (specializeRationalSlice P) (specializeRationalSlice Q)
    (specializeRationalSlice A) (specializeRationalSlice B) Jc hJc t₀ z ε hε
    (specializeRationalSlice_eval_continuous P z).continuousAt
  · rw [funext hlead]
    exact continuousAt_const
  · rw [hlead]
    exact_mod_cast hlc
  · apply Eventually.of_forall
    intro t
    rw [specializeRationalSlice,specializeRationalSlice,
      natDegree_map_of_leadingCoeff_ne_zero _ (hlcn t),
      natDegree_map_of_leadingCoeff_ne_zero _ (hlcn t₀)]
  · exact hshared
  · intro t
    have H := congrArg (fun P => specializeRationalSlice P t) hbez
    simpa only [specializeRationalSlice,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Jc,← MvPolynomial.eval₂_eq_eval_map,MvPolynomial.coe_eval₂Hom] using H

#print axioms rational_slice_zero_free
end KiwiLean.P3a
