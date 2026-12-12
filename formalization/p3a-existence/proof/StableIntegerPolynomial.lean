import PolydiscJensen
import Mathlib.NumberTheory.MahlerMeasure
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem integer_polynomial_mahler_ge_one (P : ℤ[X]) (hP : P≠0) :
    1 ≤ (P.map (algebraMap ℤ ℂ)).mahlerMeasure := by
  apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
  change (1:ℝ)≤‖(P.leadingCoeff:ℂ)‖
  rw [Complex.norm_intCast]
  have H := leadingCoeff_ne_zero.mpr hP
  have H' : (0:ℤ) < |P.leadingCoeff| := abs_pos.mpr H
  exact_mod_cast (show (1:ℤ) ≤ |P.leadingCoeff| from by omega)

theorem integer_stable_unit_roots (P : ℤ[X]) (hc : IsUnit (P.coeff 0))
    (h : ∀ z,‖z‖<1 → (P.map (algebraMap ℤ ℂ)).eval z≠0) :
    IsUnit P.leadingCoeff ∧ ∀ z∈(P.map (algebraMap ℤ ℂ)).roots, ‖z‖=1 := by
  let Q := P.map (algebraMap ℤ ℂ)
  have hp : P≠0 := by
    intro hz
    simp [hz] at hc
  have hl : 1≤‖Q.leadingCoeff‖ := by
    rw [show Q.leadingCoeff=(P.leadingCoeff:ℂ) from
      leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) P,Complex.norm_intCast]
    have H : (0:ℤ) < |P.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
    exact_mod_cast (show (1:ℤ)≤|P.leadingCoeff| from by omega)
  have hM : Q.mahlerMeasure=1 := by
    rw [stable_disc_mahler_eq_constant_norm Q h]
    rw [show Q.coeff 0=(P.coeff 0:ℂ) from Polynomial.coeff_map _ _,Complex.norm_intCast]
    rcases Int.isUnit_iff.mp hc with he | he <;> simp [he]
  have hl' : ‖Q.leadingCoeff‖=1 :=
    le_antisymm ((leadingCoeff_le_mahlerMeasure Q).trans_eq hM) hl
  have hu : IsUnit P.leadingCoeff := by
    rw [show Q.leadingCoeff=(P.leadingCoeff:ℂ) from
      leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) P,Complex.norm_intCast] at hl'
    exact Int.isUnit_iff_abs_eq.mpr (by exact_mod_cast hl')
  refine ⟨hu,?_⟩
  intro z hz
  have hq : Q≠0 := by
    intro he
    have H : Q.eval 0=0 := by rw [he,eval_zero]
    exact h 0 (by norm_num) H
  have hz1 : 1≤‖z‖ := le_of_not_gt (fun hl => h z hl ((mem_roots hq).mp hz))
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hl',one_mul,
    ← Multiset.cons_erase hz,Multiset.map_cons,Multiset.prod_cons,max_eq_right hz1] at hM
  have hg (T : Multiset ℂ) : 1≤(T.map (fun x => max 1 ‖x‖)).prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih
  have H := mul_le_mul_of_nonneg_left (hg (Q.roots.erase z)) (norm_nonneg z)
  rw [mul_one,hM] at H
  exact le_antisymm H hz1

noncomputable def integerMonomialSlice {σ : Type*} (V : MvPolynomial σ ℤ)
    (w : σ→ℕ) : ℤ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.X ^ w i) V

theorem integerMonomialSlice_map {σ : Type*} (V : MvPolynomial σ ℤ) (w : σ→ℕ) :
    (integerMonomialSlice V w).map (algebraMap ℤ ℂ) =
      polyDiscMonomialSlice V w (fun _ => 1) := by
  change Polynomial.mapRingHom (algebraMap ℤ ℂ) (MvPolynomial.eval₂ _ _ V) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.mapRingHom (algebraMap ℤ ℂ)).comp Polynomial.C =
      Polynomial.C.comp (algebraMap ℤ ℂ) := by ext a; simp
  rw [hcomp,polyDiscMonomialSlice]
  simp

/-- All positive integral monomial specializations of the stable
denominator have unit leading coefficient and only unit-modulus roots. -/
theorem stable_integer_monomial_slice_unit_roots {σ : Type*}
    (V : MvPolynomial σ ℤ) (hc : IsUnit (MvPolynomial.constantCoeff V))
    (h : ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → MvPolynomial.eval₂ (algebraMap ℤ ℂ) z V≠0)
    (w : σ→ℕ) (hw : ∀ i,0<w i) :
    IsUnit (integerMonomialSlice V w).leadingCoeff ∧
      ∀ z∈((integerMonomialSlice V w).map (algebraMap ℤ ℂ)).roots, ‖z‖=1 := by
  apply integer_stable_unit_roots (integerMonomialSlice V w)
  · have H := constant_polyDiscMonomialSlice V w hw (fun _ => 1)
    rw [←integerMonomialSlice_map,Polynomial.coeff_map] at H
    have H' := (FaithfulSMul.algebraMap_injective ℤ ℂ) H
    rwa [H']
  · intro z hz
    rw [integerMonomialSlice_map,eval_polyDiscMonomialSlice]
    apply h
    intro i
    rw [one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (hw i).ne'

theorem integer_stable_roots_are_torsion (P : ℤ[X]) (hc : IsUnit (P.coeff 0))
    (h : ∀ z,‖z‖<1 → (P.map (algebraMap ℤ ℂ)).eval z≠0) :
    ∀ z∈(P.map (algebraMap ℤ ℂ)).roots, ∃ n : ℕ, 0<n ∧ z^n=1 := by
  intro z hz
  have H := (integer_stable_unit_roots P hc h).2 z hz
  have hn : z≠0 := norm_ne_zero_iff.mp (by rw [H]; norm_num)
  have hM : (P.map (algebraMap ℤ ℂ)).mahlerMeasure=1 := by
    rw [stable_disc_mahler_eq_constant_norm _ h,Polynomial.coeff_map]
    change ‖(P.coeff 0:ℂ)‖=1
    rw [Complex.norm_intCast]
    rcases Int.isUnit_iff.mp hc with he | he <;> simp [he]
  have hM' : (P.map (Int.castRingHom ℂ)).mahlerMeasure=1 := hM
  have hz' : z∈P.aroots ℂ := hz
  exact Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hM' hn hz'

theorem polydisc_stable_integer_specializations_torsion {σ : Type*}
    (V : MvPolynomial σ ℤ) (hc : IsUnit (MvPolynomial.constantCoeff V))
    (h : ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → MvPolynomial.eval₂ (algebraMap ℤ ℂ) z V≠0)
    (w : σ→ℕ) (hw : ∀ i,0<w i) :
    ∀ z∈((integerMonomialSlice V w).map (algebraMap ℤ ℂ)).roots,
      ∃ n : ℕ, 0<n ∧ z^n=1 := by
  apply integer_stable_roots_are_torsion (integerMonomialSlice V w)
  · have H := constant_polyDiscMonomialSlice V w hw (fun _ => 1)
    rw [←integerMonomialSlice_map,Polynomial.coeff_map] at H
    rwa [(FaithfulSMul.algebraMap_injective ℤ ℂ) H]
  · intro z hz
    rw [integerMonomialSlice_map,eval_polyDiscMonomialSlice]
    apply h
    intro i
    rw [one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (hw i).ne'

#print axioms polydisc_stable_integer_specializations_torsion
#print axioms stable_integer_monomial_slice_unit_roots
#print axioms integer_stable_unit_roots
end KiwiLean.P3a
