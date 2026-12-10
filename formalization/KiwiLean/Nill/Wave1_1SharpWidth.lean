import KiwiLean.Nill.Wave1_1ScaledFaceMass
import KiwiLean.Nill.Wave1_1ScaledSimplexWidth
import KiwiLean.Nill.Wave1_1SharpRateNumerics
import KiwiLean.Nill.Wave1_1EulerianPositive

open Set Polynomial
open scoped Polynomial
namespace KiwiLean.Wave1_1

theorem shiftedEulerian_eval_one (d : ℕ) :
    (shiftedEulerian d).eval 1 = (d.factorial:ℝ) := by
  induction d with
  | zero => simp [shiftedEulerian]
  | succ d ih =>
    simp only [shiftedEulerian,eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one,sub_self, mul_zero,zero_mul,
      mul_one,add_zero,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

set_option maxHeartbeats 300000 in
/-- The dilated standard lattice simplex has exact width m and some
normalized coefficient differs from its limiting Eulerian coefficient
by at least 1/((d+1)m), in every positive dimension. -/
theorem local_ehrhart_inverse_width_is_sharp {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    let P := convexHull ℝ (range (scaledSimplexVertex (d := d) (m:ℝ)))
    let : Fintype (exposedFaceSet P) := (exposedFaceSet_finite (finite_range _)).fintype
    let A := Pi.basisFun ℝ (Fin d)
    let p := actualLocalEhrhart A P
    let V := (ordinaryNumerator A P).eval 1
    PiIntegralWidthAtLeast P m ∧ (∀ w, PiIntegralWidthAtLeast P w → w ≤ m) ∧
    V = (m:ℝ)^d ∧
    ∃ j ≤ d, 1/(((d:ℝ)+1)*m) ≤
      |p.coeff j/V - (shiftedEulerian d).coeff j/(d.factorial:ℝ)| := by
  classical
  let mR : ℝ := m
  have hmN : 0 < m := by omega
  have hm0 : 0 < mR := by dsimp [mR]; exact_mod_cast hmN
  let B : AffineBasis (Option (Fin d)) ℝ (Fin d → ℝ) := scaledSimplexBasis hm0.ne'
  let P := convexHull ℝ (range (scaledSimplexVertex (d := d) mR))
  let : Fintype (exposedFaceSet P) := (exposedFaceSet_finite (finite_range _)).fintype
  dsimp only
  let A := Pi.basisFun ℝ (Fin d)
  let p := actualLocalEhrhart A P
  let V := (ordinaryNumerator A P).eval 1
  have Hwidth := scaled_simplex_width_exact hd hmN
  have hB : (B : Option (Fin d) → (Fin d → ℝ)) = scaledSimplexVertex mR := rfl
  have hP : simplexFace B Finset.univ = P := by rw [simplexFace,Finset.coe_univ,Set.image_univ,hB]
  have hdS : (Finset.univ : Finset (Option (Fin d))).card = d+1 := by simp
  have hV : V = mR^d := by
    have H := scaled_face_ordinary_mass (d := d) hmN (Finset.univ : Finset (Option (Fin d)))
    change (ordinaryNumerator A (simplexFace B Finset.univ)).eval 1 = _ at H
    rw [hP,ite_eq_left Finset.univ_nonempty,hdS,Nat.add_sub_cancel] at H
    exact H
  have hPmass : mR * p.eval 1 = (mR-1)^(d+1)+(-1:ℝ)^(d+1)*(mR-1) := by
    let g : Fintype (exposedFaceSet (convexHull ℝ (range B))) := (exposedFaceSet_finite (finite_range B)).fintype
    have H := @simplex_local_eval_one (Fin d → ℝ) (Option (Fin d)) (Fin d) _ _ _ _ B g A mR
      (scaled_face_ordinary_mass (d := d) hmN)
    rw [Fintype.card_option,Fintype.card_fin] at H
    exact H
  have hdef : 1/mR ≤ 1-p.eval 1/V := by
    have H := simplex_mass_deficit d hd mR (by dsimp [mR]; exact_mod_cast hm)
    rw [← hPmass] at H
    rw [hV]
    convert H using 1
    rw [pow_succ]
    field_simp
  refine ⟨Hwidth.1,Hwidth.2,hV,?_⟩
  let q := Polynomial.C ((d.factorial:ℝ)⁻¹)*(shiftedEulerian d) - Polynomial.C V⁻¹*p
  have hEval : q.eval 1 = 1-p.eval 1/V := by
    simp only [q,eval_sub,eval_mul,eval_C,shiftedEulerian_eval_one,mul_comm V⁻¹,← div_eq_mul_inv]
    have hd' : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    rw [inv_mul_cancel₀ hd']
  have hDegree : q.natDegree ≤ d := by
    have hr := simplexFace_rank B (Finset.univ : Finset (Option (Fin d)))
    rw [hP,hdS] at hr
    have hp := actualLocalEhrhart_degree A P
    rw [hr,Nat.add_sub_cancel] at hp
    have hh : (shiftedEulerian d).natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr
      (fun k hk => eulerian_coeff_above d k hk)
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le ..).trans hh) ((natDegree_C_mul_le ..).trans hp))
  have he : q.eval 1 = ∑ j ∈ Finset.range (d+1), q.coeff j := by
    rw [Polynomial.eval_eq_sum_range' (n := d+1) (by omega)]
    simp
  by_contra! H
  have hc : ∀ j ∈ Finset.range (d+1), q.coeff j < 1/(((d:ℝ)+1)*mR) := by
    intro j hj
    have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hq : q.coeff j = - (p.coeff j / V - (shiftedEulerian d).coeff j / d.factorial) := by
      simp [q,div_eq_mul_inv,mul_comm]
    rw [hq]
    exact (neg_le_abs _).trans_lt (H j hj')
  have H' : (∑ j ∈ Finset.range (d+1), q.coeff j) <
      ∑ _j ∈ Finset.range (d+1), 1/(((d:ℝ)+1)*mR) := by
    exact Finset.sum_lt_sum (fun i hi => (hc i hi).le)
      ⟨0,Finset.mem_range.mpr (by omega),hc 0 (Finset.mem_range.mpr (by omega))⟩
  rw [← he,hEval] at H'
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H'
  have hsame : ((d:ℝ)+1)*(1/(((d:ℝ)+1)*mR)) = 1/mR := by field_simp
  rw [hsame] at H'
  exact H'.not_ge hdef

#print axioms local_ehrhart_inverse_width_is_sharp
end KiwiLean.Wave1_1
