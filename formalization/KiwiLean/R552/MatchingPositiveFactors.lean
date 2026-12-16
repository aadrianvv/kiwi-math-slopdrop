import KiwiLean.R552.MatchingNegativeRoots
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Positive reciprocal linear factors of the real matching polynomial

Heilmann–Lieb gives exactly the factors needed for the real and complex
tilts.  The normalization follows by evaluating the product at zero;
there is no missing constant or implicit degree assumption.
-/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V]

theorem realMatchingPolynomial_factors :
    ∃ rates : Multiset ℝ, (∀ a ∈ rates, 0 < a) ∧
      rates.card = (realMatchingPolynomial G).natDegree ∧
      realMatchingPolynomial G = (rates.map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod := by
  let p : ℂ[X] := (matchingPolynomial G).map (Nat.castRingHom ℂ)
  let s := p.roots
  have hp0 : p.coeff 0 = 1 := by simp [p]
  have hp : p ≠ 0 := by intro h; rw [h,Polynomial.coeff_zero] at hp0; exact zero_ne_one hp0
  have hs : p.Splits := IsAlgClosed.splits p
  let ρ (z : ℂ) : ℝ := -1/z.re
  let f (z : ℂ) : ℂ[X] := 1 + Polynomial.C (ρ z:ℂ)*X
  let g (z : ℂ) : ℂ[X] := Polynomial.C (-z)
  have hR (z : ℂ) (hz : z ∈ s) : 0 < ρ z ∧ (ρ z:ℂ) = -1/z := by
    have H := (Polynomial.mem_roots hp).mp hz
    change ((matchingPolynomial G).map (Nat.castRingHom ℂ)).eval z = 0 at H
    rw [← Polynomial.eval₂_eq_eval_map] at H
    obtain ⟨r,hr,hz'⟩ := complexMatchingValue_root_negative G H
    rw [hz']
    simp only [ρ,Complex.ofReal_re,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one]
    exact ⟨div_pos_of_neg_of_neg (by norm_num) hr,trivial⟩
  have hFactors (z : ℂ) (hz : z ∈ s) : X-Polynomial.C z = g z*f z := by
    have h := (hR z hz).2
    have hz0 : z ≠ 0 := by
      intro he
      subst z
      have hh := (hR 0 hz).1
      simp [ρ] at hh
    have he : (-z)*(-1/z) = 1 := by field_simp [hz0]
    change (X:ℂ[X])-Polynomial.C z = Polynomial.C (-z)*(1+Polynomial.C (ρ z:ℂ)*X)
    rw [h,mul_add,mul_one,← mul_assoc,← Polynomial.C_mul,he,Polynomial.C_1,one_mul,Polynomial.C_neg]
    ring
  have hP : p = Polynomial.C (p.leadingCoeff*(s.map fun z => -z).prod) * (s.map f).prod := calc
    _ = Polynomial.C p.leadingCoeff * (s.map (X-Polynomial.C ·)).prod := hs.eq_prod_roots
    _ = Polynomial.C p.leadingCoeff * (s.map fun z => g z*f z).prod := by
      exact congrArg (fun w : Multiset ℂ[X] => Polynomial.C p.leadingCoeff*w.prod)
        (Multiset.map_congr rfl hFactors)
    _ = _ := by
      rw [Multiset.prod_map_mul]
      have hG : (s.map g).prod = Polynomial.C ((s.map fun z => -z).prod) := by
        simp only [map_multiset_prod,Multiset.map_map,Function.comp_def,g]
      rw [hG,← mul_assoc,← map_mul]
  have hConst : p.leadingCoeff*(s.map fun z => -z).prod = 1 := by
    have hEval := congrArg (fun w : ℂ[X] => w.eval 0) hP
    conv_lhs at hEval => rw [← Polynomial.coeff_zero_eq_eval_zero, hp0]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_multiset_prod,
      Multiset.map_map,Function.comp_def,f,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_X,mul_zero,add_zero,Multiset.prod_map_one,mul_one] at hEval
    exact hEval.symm
  have hProd : p = (s.map f).prod := by
    simpa only [hConst,map_one,one_mul] using hP
  let rates := s.map ρ
  have hMap : (realMatchingPolynomial G).map Complex.ofRealHom = p := by
    rw [realMatchingPolynomial_eq_map,Polynomial.map_map]
    congr 1
  have hDegree : (realMatchingPolynomial G).natDegree = p.natDegree := by
    rw [← hMap,Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  refine ⟨rates,?_,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
    exact (hR z hz).1
  · simp only [rates,Multiset.card_map,hDegree]
    exact hs.natDegree_eq_card_roots.symm
  · apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [hMap,hProd]
    change (s.map f).prod =
      (Polynomial.mapRingHom Complex.ofRealHom) ((rates.map fun a => (1:ℝ[X])+Polynomial.C a*X).prod)
    rw [map_multiset_prod]
    simp only [rates,Multiset.map_map,Function.comp_def]
    apply congrArg Multiset.prod
    refine Multiset.map_congr rfl (fun z _ => ?_)
    change (1:ℂ[X])+Polynomial.C (ρ z:ℂ)*X =
      ((1:ℝ[X])+Polynomial.C (ρ z)*X).map Complex.ofRealHom
    simp

#print axioms realMatchingPolynomial_factors

end KiwiLean.R552
