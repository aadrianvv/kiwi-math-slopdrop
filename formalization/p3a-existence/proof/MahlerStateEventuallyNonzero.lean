import MahlerReachableGrowth
import PolynomialCircleBound
import ExactFormalReduction

namespace KiwiLean.P3a
open PowerSeries Polynomial Filter
open scoped BigOperators Classical

/-- A nonzero reachable multiplier gives a state that is nonzero throughout
a sufficiently thin annulus inside the unit disc. -/
theorem actual_mahler_state_eventually_nonzero {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c)
    {β : ℕ} (hβ : 0 < β) (G : ℤ⟦X⟧) (K M P : ℤ[X]) (hP0 : P ≠ 0)
    (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ.ne' G)
    (hM : characteristicSeries A = (M:ℤ⟦X⟧)*G) (hP : MahlerReachable β K M P) :
    ∃ r : ℝ, 0 ≤ r ∧ r<1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖<1 →
      evalAbsSeries ((P:ℤ⟦X⟧)*G) z ≠ 0 := by
  obtain ⟨U,_,H,_,hU0,_,_,_,_,_,_,_,hH,_⟩ :=
    normalized_counts_cyclotomic_reduction w hw A hA N c hc hcount
  let f := algebraMap ℤ ℂ
  have hf : Function.Injective f := Int.cast_injective
  have hU : U ≠ 0 := by intro hx; simp [hx] at hU0
  have mapped_nonzero (Q : ℤ[X]) (hq : Q ≠ 0) : Q.map f ≠ 0 := by
    intro he
    exact hq (Polynomial.map_injective f hf (by simpa using he))
  obtain ⟨rU,hrU,hrU1,hRU⟩ := polynomial_radial_lower (U.map f)
  obtain ⟨rP,hrP,hrP1,hRP⟩ := polynomial_radial_lower (P.map f)
  refine ⟨max rU rP,hrU.trans (le_max_left _ _),max_lt hrU1 hrP1,?_⟩
  intro z hz' hz
  have he (Q : ℂ[X]) (hQ : Q ≠ 0)
      (hq : ‖Q.leadingCoeff‖*(1-‖z‖)^Q.natDegree ≤ ‖Q.eval z‖) : Q.eval z ≠ 0 := by
    apply norm_pos_iff.mp
    refine (mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ))
      (pow_pos (sub_pos.mpr hz) _)).trans_le hq
  have hUz := he (U.map f) (mapped_nonzero U hU) (hRU z ((le_max_left _ _).trans hz') hz)
  have hPz := he (P.map f) (mapped_nonzero P hP0) (hRP z ((le_max_right _ _).trans hz') hz)
  have hF0 : evalAbsSeries (characteristicSeries A) z ≠ 0 := by
    have Hdata := hH z hz
    rw [Hdata.2.2.1, ←Polynomial.eval_map]
    exact mul_ne_zero hUz Hdata.2.1
  let S := (P:ℤ⟦X⟧)*G
  obtain ⟨k,a,_,hsub⟩ := reachable_state_subsequence hβ G K M P hG hP
  rw [←hM] at hsub
  have hs : Summable (fun n => ‖evalTerm S z n‖) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    unfold evalTerm S
    rw [hsub]
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split_ifs <;> simp [norm_pow]
  have hA0 : Summable (fun n => ‖evalTerm (characteristicSeries A) z n‖) := by
    simpa using evalTerm_expand_characteristic_summable A 1 one_ne_zero z hz
  have hcross : (P:ℤ⟦X⟧)*characteristicSeries A = (M:ℤ⟦X⟧)*S := by rw [hM]; unfold S; ring
  have hl := (evalAbsSeries_mul (P:ℤ⟦X⟧) _ z (evalAbsSeries_poly P z).1 hA0).2
  have hr := (evalAbsSeries_mul (M:ℤ⟦X⟧) S z (evalAbsSeries_poly M z).1 hs).2
  rw [hcross,hr,(evalAbsSeries_poly M z).2,(evalAbsSeries_poly P z).2] at hl
  have hPz' : P.eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
    rw [←Polynomial.eval_map,show Int.castRingHom ℂ = f by exact Subsingleton.elim _ _]
    exact hPz
  exact fun Hzero => (mul_ne_zero hPz' hF0) (by rw [←hl,Hzero,mul_zero])

#print axioms actual_mahler_state_eventually_nonzero
end KiwiLean.P3a
