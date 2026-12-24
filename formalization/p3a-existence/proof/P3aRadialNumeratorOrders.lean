import TorsionMultiplicityCount
import BoundedActualEuler
import P3aOnsetCandidateNumerators

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

/-- The arithmetic mass and radial recurrences use the same normalized
torsion factor and the exact original count hypothesis. -/
theorem normalized_counts_have_radial_numerator {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N c : ℕ) (hc : 0<c) (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (Q U R : ℤ[X]) (B : ℤ⟦X⟧) (D : Multiset ℕ) (f : ℕ→ℝ),
      Q.natDegree ≤ N ∧ Q.eval 1=c ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A))=(Q:ℤ⟦X⟧) ∧
      Q=(∏ i,U.comp (Polynomial.X^(w i)))*R ∧
      U.coeff 0=1 ∧ U.eval 1≠0 ∧ PowerSeries.constantCoeff B=1 ∧
      characteristicSeries A=(U:ℤ⟦X⟧)*B ∧
      (∀ j∈D,1<j) ∧ R=(D.map (fun j => cyclotomic j ℤ)).prod ∧
      (c:ℤ)=((U.eval 1)^(Fintype.card ι))*(R.eval 1) ∧
      f 1=-((Fintype.card ι : ℝ)⁻¹) ∧ (∀ n>0,-((Fintype.card ι : ℝ)⁻¹)≤f n) ∧
      ∀ n>1, (∑ i,f (n/n.gcd (w i))) = (D.count n:ℝ) := by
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
    have hV : (∏ i, PowerSeries.expand (w i) (hw i).ne' (U:ℤ⟦X⟧))=(V:ℤ⟦X⟧) := by
      change _=(Polynomial.coeToPowerSeries.ringHom (R:=ℤ)) (∏ i,U.comp (Polynomial.X^(w i)))
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => poly_coe_expand U (hw i).ne'
    rw [Polynomial.coe_mul]
    rw [hV] at H
    calc (Q:ℤ⟦X⟧) = (1-PowerSeries.X)*((V:ℤ⟦X⟧)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B)) := H.symm
         _ = _ := by rw [←hR];ring
  have Hmass := congrArg (fun P : ℤ[X] => P.eval 1) HE
  rw [hQ1,Polynomial.eval_mul,show V.eval 1 = (U.eval 1)^Fintype.card ι from by
    unfold V
    simp [Polynomial.eval_prod,Polynomial.eval_comp]] at Hmass
  obtain ⟨L,hL,_,_,hRat⟩ := torsion_quotient_joint_euler R hR0 hR1 hT
  obtain ⟨g,M,_,hg,hg1,hge⟩ := exists_normalized_angular_profile w hw A hA N c hc hcount
    U R H hU0 hR0 hH hUnt
  obtain ⟨f,hf1,hfb,hfreq⟩ := exists_radial_order_profile w R hR0 L hL hRat g M _ hg hg1 hge
  have hnz : U.eval 1 ≠ 0 := by
    intro hz
    rw [hz,zero_pow Fintype.card_ne_zero,zero_mul] at Hmass
    exact hc.ne' (by exact_mod_cast Hmass)
  have hd := (actual_numerator_degree_iff w hw A N c Q hQ1 hQ).mpr hcount
  refine ⟨Q,U,R,B,D,f,hd,hQ1,hQ,HE,hU0,hnz,hB,hAB,hD,hRD,Hmass,hf1,
    fun n hn => (hfb n hn).2,?_⟩
  intro n hn
  have hp := Nat.zero_lt_one.trans hn
  let z : ℂ := Complex.exp (2*Real.pi*Complex.I/n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hp.ne'
  have Htail := torsion_quotient_order_euler_tail R hR0 L hL hRat hp hz
  rw [hRD,cyclotomic_product_rootMultiplicity_count D (fun j hj => Nat.zero_lt_one.trans (hD j hj)) n hz,
    ite_eq_right hn.ne',sub_zero] at Htail
  rw [hfreq n hp]
  have hcast := congrArg (fun x : ℤ => (x : ℝ)) Htail.symm
  push_cast at hcast
  simpa only [Int.cast_sum, Multiset.map_map, Function.comp_apply, apply_ite, Int.cast_zero] using hcast

#print axioms normalized_counts_have_radial_numerator
end KiwiLean.P3a
