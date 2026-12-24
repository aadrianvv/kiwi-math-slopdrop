import ExactDiskDivisor
import DivisorQuotient
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- After division by the weighted dilations of the exact zero divisor,
the remaining numerator is integral and has only roots of unity. -/
theorem remove_weighted_nontorsion_divisor {J : Type*} [Fintype J] {k m : ℕ}
    (hk : 0 < k) (w : J → ℕ) (hw : ∀ i, k < w i) (U Q : ℤ[X])
    (hU : U.coeff 0 = 1) (hQ : Q.coeff 0 = 1)
    (hs : ∀ z, ¬IsNontorsionPoint z → (U.map (algebraMap ℤ ℂ)).rootMultiplicity z = 0)
    (hr : ∀ y : ℂ, IsNontorsionPoint y →
      m * (U.map (algebraMap ℤ ℂ)).rootMultiplicity (y^k) +
        ∑ i, (U.map (algebraMap ℤ ℂ)).rootMultiplicity (y^w i) =
      (Q.map (algebraMap ℤ ℂ)).rootMultiplicity y) :
    ∃ R : ℤ[X], R.coeff 0 = 1 ∧
      Q = ((U.comp (X^k))^m * ∏ i, U.comp (X^w i)) * R ∧
      ∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y^n = 1 := by
  let f := algebraMap ℤ ℂ
  let W := (U.comp (X^k))^m * ∏ i, U.comp (X^w i)
  have he (t : ℕ) (ht : 0 < t) : (U.comp (X^t)).eval 0 = 1 := by
    rw [eval_comp, eval_pow, eval_X, zero_pow ht.ne', ← coeff_zero_eq_eval_zero, hU]
  have hw0 : W.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0 : ℤ)) ((U.comp (X^k))^m * ∏ i, U.comp (X^w i)) = 1
    rw [map_mul, map_pow, map_prod]
    change ((U.comp (X^k)).eval 0)^m * ∏ i, (U.comp (X^w i)).eval 0 = 1
    simp [he, hk, fun i => hk.trans (hw i)]
  have nonzero (V : ℤ[X]) (h : V.coeff 0 = 1) : V.map f ≠ 0 := by
    intro ht
    have H := congrArg (fun p : ℂ[X] => p.coeff 0) ht
    rw [coeff_map,h,map_one,coeff_zero] at H
    exact one_ne_zero H
  have hc : W.map f ≠ 0 := nonzero W hw0
  have hq : Q.map f ≠ 0 := nonzero Q hQ
  have uu : U.map f ≠ 0 := nonzero U hU
  have hf (t : ℕ) (ht : 0 < t) : (U.comp (X^t)).map f ≠ 0 :=
    nonzero _ ((coeff_zero_eq_eval_zero _).trans (he t ht))
  have hcomp (t : ℕ) (ht : 0 < t) {y : ℂ} (hy : y ≠ 0) :
      ((U.comp (X^t)).map f).rootMultiplicity y = (U.map f).rootMultiplicity (y^t) := by
    rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact rootMultiplicity_comp_X_pow _ uu ht hy
  have hprof (y : ℂ) (hy : y ≠ 0) :
      (W.map f).rootMultiplicity y = m * (U.map f).rootMultiplicity (y^k) +
        ∑ i, (U.map f).rootMultiplicity (y^w i) := by
    change ((mapRingHom f) ((U.comp (X^k))^m * ∏ i, U.comp (X^w i))).rootMultiplicity y = _
    rw [map_mul,map_pow,map_prod]
    simp only [coe_mapRingHom]
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (hf k hk))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => hf _ (hk.trans (hw i))))),
      rootMultiplicity_pow_nonzero _ (hf k hk),
      hcomp k hk hy, rootMultiplicity_prod_nonzero _ _ (fun i _ => hf _ (hk.trans (hw i)))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hcomp _ (hk.trans (hw i)) hy
  have hzero (y : ℂ) (hy : ¬IsNontorsionPoint y) : (W.map f).rootMultiplicity y = 0 := by
    by_cases hz : y = 0
    · subst y
      apply rootMultiplicity_eq_zero
      rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, hw0, map_one]
      exact one_ne_zero
    rw [hprof y hz, hs _ (hy ∘ IsNontorsionPoint.of_pow hk), mul_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ => hs _ (hy ∘ IsNontorsionPoint.of_pow (hk.trans (hw i)))
  have exactprof (y : ℂ) (hy : IsNontorsionPoint y) :
      (W.map f).rootMultiplicity y = (Q.map f).rootMultiplicity y :=
    (hprof y hy.1).trans (hr y hy)
  have hdvd : W.map f ∣ Q.map f := by
    apply (IsAlgClosed.splits (W.map f)).dvd_of_roots_le_roots hc
    classical
    rw [Multiset.le_iff_count]
    intro y
    rw [count_roots, count_roots]
    by_cases hy : IsNontorsionPoint y
    · exact (exactprof y hy).le
    · rw [hzero y hy]; exact Nat.zero_le _
  obtain ⟨R,hR⟩ := dvd_over_integers_of_normalized_complex_dvd hw0 hdvd
  have hR0 : R.coeff 0 = 1 := by
    have H := congrArg (fun p : ℤ[X] => p.coeff 0) hR
    rw [hQ, mul_coeff_zero, hw0, one_mul] at H
    exact H.symm
  refine ⟨R,hR0,hR,?_⟩
  intro y hyr
  have hprod : Q.map f = W.map f * R.map f := by rw [hR, Polynomial.map_mul]
  have hzr : y ≠ 0 := by
    intro hy
    subst y
    have H : (R.map f).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, coeff_map, hR0,map_one]
    exact one_ne_zero (H.symm.trans hyr)
  by_contra! hnt
  have hh := exactprof y ⟨hzr,fun n hn he => hnt n hn he⟩
  have nonzero_prod : W.map f * R.map f ≠ 0 := hprod ▸ hq
  rw [hprod,rootMultiplicity_mul nonzero_prod] at hh
  have H := (rootMultiplicity_pos (p:=R.map f) (x:=y) (nonzero R hR0)).mpr hyr
  omega

#print axioms remove_weighted_nontorsion_divisor
end KiwiLean.P3a
