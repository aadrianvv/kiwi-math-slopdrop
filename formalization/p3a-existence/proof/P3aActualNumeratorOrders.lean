import TorsionMultiplicityCount
import DivisorPowerComposition
import CyclotomicPrimeMass

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- The actual weighted numerator has, at any primitive root, exactly
the multiplicity prescribed by its torsion factors. The same multiset
gives the prime valuations of the eventual constant. -/
theorem normalized_counts_have_numerator_orders {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c) :
    ∃ (Q : ℤ[X]) (D : Multiset ℕ) (u : ℕ), Q ≠ 0 ∧
      (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
          (Q : ℤ⟦X⟧) ∧
      (∀ (n : ℕ) (ζ : ℂ), 0 < n → IsPrimitiveRoot ζ n →
        (Q.map (algebraMap ℤ ℂ)).rootMultiplicity ζ = D.count n) ∧
      ∀ p : ℕ, p.Prime → c.factorization p =
        Fintype.card ι * u.factorization p +
        (D.map (fun n => if ∃ j : ℕ, n=p^(j+1) then 1 else 0)).sum := by
  obtain ⟨U,R,H,B,hU0,hR0,hR1,_,hB,hAB,hR,hT,hH,hUnt⟩ :=
    normalized_counts_cyclotomic_reduction w hw A hA N c hc hcount
  obtain ⟨D,hD,hRD⟩ := torsion_polynomial_eq_cyclotomic_product R hR0 hR1 hT
  obtain ⟨Q,hQ1,hQ⟩ := exact_weighted_product_of_eventual_constancy hw A N c hcount
  let V : ℤ[X] := ∏ i, U.comp (Polynomial.X^(w i))
  have HE : Q=V*R := by
    apply Polynomial.coe_injective
    have H := hQ
    rw [hAB] at H
    simp_rw [map_mul] at H
    rw [Finset.prod_mul_distrib] at H
    have hV : (V:ℤ⟦X⟧) = ∏ i, PowerSeries.expand (w i) (hw i).ne' (U:ℤ⟦X⟧) := by
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => (poly_coe_expand U (hw i).ne').symm
    rw [Polynomial.coe_mul]
    rw [←hV] at H
    calc (Q:ℤ⟦X⟧) = (1-PowerSeries.X)*((V:ℤ⟦X⟧)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B)) := H.symm
      _ = _ := by rw [←hR];ring
  have Hmass := congrArg (fun P : ℤ[X] => P.eval 1) HE
  rw [hQ1,Polynomial.eval_mul,show V.eval 1 = (U.eval 1)^Fintype.card ι from by
    unfold V
    simp [Polynomial.eval_prod,Polynomial.eval_comp]] at Hmass
  have hnz : U.eval 1 ≠ 0 := by
    intro hz
    rw [hz,zero_pow Fintype.card_ne_zero,zero_mul] at Hmass
    exact hc.ne' (by exact_mod_cast Hmass)
  have hQ0 : Q ≠ 0 := by
    intro hz
    have hh := hQ1
    rw [hz,Polynomial.eval_zero] at hh
    exact hc.ne' (by exact_mod_cast hh.symm)
  refine ⟨Q,D,(U.eval 1).natAbs,hQ0,hQ,?_,?_⟩
  · intro n ζ hn hζ
    let f := algebraMap ℤ ℂ
    have hf : Function.Injective f := Int.cast_injective
    have hmap : Q.map f ≠ 0 := fun h => hQ0 (Polynomial.map_injective f hf (by simpa using h))
    rw [HE,Polynomial.map_mul] at hmap ⊢
    rw [Polynomial.rootMultiplicity_mul hmap]
    have hV : (V.map f).rootMultiplicity ζ = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      unfold Polynomial.IsRoot V
      simp only [Polynomial.map_prod,Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.eval_prod,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_map]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have ht : ¬IsNontorsionPoint (ζ^(w i)) := by
        intro h
        have hbad : (ζ^(w i))^n = 1 := by rw [pow_right_comm,hζ.pow_eq_one,one_pow]
        exact (h.2 n hn) hbad
      exact hUnt _ ht
    rw [hV,zero_add,hRD,cyclotomic_product_rootMultiplicity_count D
      (fun j hj => Nat.zero_lt_one.trans (hD j hj)) n hζ]
  · intro p hp
    have HH := congrArg Int.natAbs Hmass
    rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at HH
    have hU : (U.eval 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnz
    have hRne : (R.eval 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hR1
    conv_lhs => rw [HH]
    rw [Nat.factorization_mul (pow_ne_zero _ hU) hRne,Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,torsion_numerator_prime_factorization R D hD hRD p hp]

#print axioms normalized_counts_have_numerator_orders
end KiwiLean.P3a
