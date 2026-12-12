import MahlerWeightedLeadingProduct
import P3aMahlerWeightedPolynomial
import DivisorPowerComposition
import PrimitiveStateMultiplicity

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

theorem rootMultiplicity_finset_prod_complex {ι : Type*} (S : Finset ι)
    (P : ι → ℂ[X]) (hP : ∀ i∈S, P i ≠ 0) (ζ : ℂ) :
    (∏ i ∈ S, P i).rootMultiplicity ζ = ∑ i ∈ S, (P i).rootMultiplicity ζ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (hP i (Finset.mem_insert_self _ _))
          (Finset.prod_ne_zero_iff.mpr (fun k hk => hP k (Finset.mem_insert_of_mem hk)))),
        ih fun k hk => hP k (Finset.mem_insert_of_mem hk)]

theorem polynomial_map_expand_complex (β : ℕ) (Q : ℤ[X]) :
    (Polynomial.expand ℤ β Q).map (algebraMap ℤ ℂ) =
      Polynomial.expand ℂ β (Q.map (algebraMap ℤ ℂ)) := by
  rw [Polynomial.expand_eq_comp_X_pow, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    ←Polynomial.expand_eq_comp_X_pow]

/-- At primitive points where every weight acts as a permutation on the
roots, the weighted product determines the exact normalized multiplier. -/
theorem actual_weighted_multiplier_product {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {β n : ℕ} (hβ : 0 < β) (hn : 1 < n)
    (hcop : ∀ i, (w i).Coprime n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hfix : ζ^β = ζ)
    (F G : ℤ⟦X⟧) (M K Q : ℤ[X]) (hM0 : M ≠ 0) (hQ0 : Q ≠ 0)
    (hG0 : PowerSeries.constantCoeff G=1)
    (hF : F=(M:ℤ⟦X⟧)*G) (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ.ne' G)
    (hQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' F)=(Q:ℤ⟦X⟧)) :
    (∏ i, (K.map (algebraMap ℤ ℂ)).eval (ζ^(w i))) =
      (β : ℂ)^((Fintype.card ι : ℤ)*((M.map (algebraMap ℤ ℂ)).rootMultiplicity ζ : ℤ)-
        ((Q.map (algebraMap ℤ ℂ)).rootMultiplicity ζ : ℤ)) := by
  let f := algebraMap ℤ ℂ
  let MC := M.map f
  let QC := Q.map f
  let KC := K.map f
  let V := ∏ i, Polynomial.expand ℂ (w i) MC
  let W := ∏ i, Polynomial.expand ℂ (w i) KC
  have hζ0 := (hζ.isUnit (by omega : n ≠ 0)).ne_zero
  have hf : Function.Injective f := Int.cast_injective
  have hMC : MC ≠ 0 := fun h => hM0 (Polynomial.map_injective f hf (by simpa [MC] using h))
  have hQC : QC ≠ 0 := fun h => hQ0 (Polynomial.map_injective f hf (by simpa [QC] using h))
  have hVe (i : ι) : Polynomial.expand ℂ (w i) MC ≠ 0 :=
    (Polynomial.expand_ne_zero (hw i)).mpr hMC
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hVe i)
  have hc := weighted_mahler_polynomial_cross w hw hβ.ne' F G M K Q hG0 hF hG hQ
  have HC := congrArg (Polynomial.map f) hc
  simp only [f,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
    Polynomial.map_pow,Polynomial.map_prod,polynomial_map_expand_complex] at HC
  have Hcross : (1-Polynomial.X^β)*QC*Polynomial.expand ℂ β V =
      (1-Polynomial.X)*Polynomial.expand ℂ β QC*V*W := by
    unfold V W QC
    simp only [map_prod,KC,MC,f]
    have he (i : ι) : Polynomial.expand ℂ β (Polynomial.expand ℂ (w i) (M.map f)) =
        Polynomial.expand ℂ (w i) (Polynomial.expand ℂ β (M.map f)) := by
      rw [Polynomial.expand_expand,Polynomial.expand_expand,Nat.mul_comm]
    simp_rw [show ∀ i : ι, Polynomial.expand ℂ β (Polynomial.expand ℂ (w i) (M.map (algebraMap ℤ ℂ))) =
      Polynomial.expand ℂ (w i) (Polynomial.expand ℂ β (M.map (algebraMap ℤ ℂ))) from he]
    simpa only [Polynomial.map_mul,map_mul,Finset.prod_mul_distrib,mul_assoc] using HC
  have hMult (i : ι) : (Polynomial.expand ℂ (w i) MC).rootMultiplicity ζ = MC.rootMultiplicity ζ := by
    rw [Polynomial.expand_eq_comp_X_pow,rootMultiplicity_comp_X_pow MC hMC (hw i) hζ0]
    exact integer_polynomial_primitive_multiplicity (by omega) (hζ.pow_of_coprime _ (hcop i)) hζ M
  have hVord : V.rootMultiplicity ζ = Fintype.card ι * MC.rootMultiplicity ζ := by
    unfold V
    rw [rootMultiplicity_finset_prod_complex Finset.univ _ (fun i _ => hVe i)]
    simp [hMult]
  have HW := weighted_mahler_leading_value hβ hζ0 (hζ.ne_one hn) hfix QC V W hQC hV0 Hcross
  rw [hVord,Nat.cast_mul] at HW
  simpa only [W,KC,MC,QC,f,Polynomial.eval_prod,Polynomial.expand_eval] using HW

#print axioms actual_weighted_multiplier_product
end KiwiLean.P3a
