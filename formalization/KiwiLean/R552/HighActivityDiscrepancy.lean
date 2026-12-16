import KiwiLean.R552.HighActivityTest
import KiwiLean.R552.HighBlockVacancy
import KiwiLean.R552.NonisolatedVacancies

/-! # The high-activity occupancy bound at actual Gibbs matchings

This packages QUADRATIC (3)–(5) and the isolate/nonisolate estimates.
All constants are explicit and uniform in the degree and order.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

theorem highActivity_scaled_slope {d U x c z : ℝ} (hd : 0 < d) (hU : 0 < U)
    (hx : 0 < x) (hxL : d/U ≤ x) (hc : 0 ≤ c) (hden : 1+x*c ≤ 3*d) (hz : 0 < z) :
    1/(12*U^3*z^4) ≤ (x^2/(2*(1+x*c)))*(1/(2*U*d*z^4)) := by
  let a := 1/(2*U*d*z^4)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have H := pow_le_pow_left₀ (by positivity : 0 ≤ d/U) hxL 2
  have hden' : 2*(1+x*c) ≤ 6*d := by linarith only [hden]
  calc
    _ = ((d/U)^2/(6*d))*a := by dsimp [a]; field_simp [hd.ne',hU.ne',hz.ne']; ring
    _ ≤ (x^2/(6*d))*a := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right H (by positivity)) ha
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden') ha

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_highActivity_slack {q D : ℕ}
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x U : ℝ} (hU : 1 ≤ U) (hx : 0 < x)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1)/U) :
    ∃ (h : ℕ → ℝ) (c : ℝ), Antitone h ∧ 0 ≤ c ∧ 1+x*c ≤ 3*((D:ℝ)+1) ∧
      (∀ i < D, 1/(2*U*((D:ℝ)+1)*((i:ℝ)+2)^4) ≤ h i-h (i+1)) ∧
      x*deriv (logDiscrepancy G q (D+1)) x =
        x^2/(2*(1+x*c))*gibbsMean G x (fun M => graphSlack G M h) := by
  let d : ℝ := ((D:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hU0 : 0 < U := by linarith only [hU]
  have hxU' : x ≤ 2*d := by
    refine hxU.trans ((div_le_iff₀ hU0).mpr ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2*d)
  obtain ⟨h,hh,hh0,hs,he⟩ := exists_highActivityTest D hU0 hx hxL hxU'
  let c := d*h 0
  have hc : 0 ≤ c := by
    have H := hh0 0 (Nat.zero_le _)
    simp only [Nat.cast_zero] at H
    exact mul_nonneg hd.le ((by positivity : 0 ≤ 1/(2*((D:ℝ)+1)*((0:ℝ)+1)^2)).trans H)
  have hE (r : ℕ) (hr : r ≤ D+1) : leftTest (D+1) h r - x*rightTest h r = c-r := by
    simpa only [Nat.cast_add,Nat.cast_one,d,c] using he r hr
  have hDen := reference_high_test_denominator_le (Nat.zero_lt_succ D) hx.le
    (by simpa only [Nat.cast_succ,d] using hxU') h hc hE
  exact ⟨h,c,hh,hc,by simpa only [Nat.cast_succ] using hDen,hs,
    discrepancy_derivative_of_test G hn hreg hx h hc hE⟩

/-- At sufficiently high activity, isolated vacancies are paid for
directly by the first slope of the occupancy comparison. -/
theorem highActivity_isolated_le {q D : ℕ} (hD : 0 < D)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x U : ℝ} (hU : 1 ≤ U) (hx : 0 < x)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1)/U) :
    gibbsMean G x (isolatedFreeCount G) ≤
      384*U^3*(x*deriv (logDiscrepancy G q (D+1)) x) := by
  let d : ℝ := ((D:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hU0 : 0 < U := by linarith only [hU]
  have hxU' : x ≤ 2*d := hxU.trans ((div_le_iff₀ hU0).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2*d)))
  obtain ⟨h,c,hh,hc,hden,hs,hDer⟩ := exists_highActivity_slack G hn hreg hU hx hxL hxU
  let a : ℝ := 1/(2*U*d*(2:ℝ)^4)
  let A : ℝ := x^2/(2*(1+x*c))
  let E := gibbsMean G x (fun M => graphSlack G M isolateTest)
  let I := gibbsMean G x (isolatedFreeCount G)
  have hS0 : 0 ≤ E := gibbsMean_nonneg G hx.le (fun M => graphSlack_nonneg G (M := M.1) isolateTest_antitone)
  have ha : a ≤ h 0-h 1 := by simpa only [a,d,Nat.cast_zero,zero_add] using hs 0 hD
  have hIsolate : d*I = x*E := by
    simpa only [Nat.cast_succ, Nat.cast_add,Nat.cast_one, I,E,d] using isolatedFree_exact G x hreg
  have hI : I ≤ 2*E := by
    apply le_of_mul_le_mul_left _ hd
    rw [hIsolate,← mul_assoc,mul_comm d (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hxU' hS0
  have hAS : 1/(192*U^3) ≤ A*a := by
    have h := highActivity_scaled_slope hd hU0 hx hxL hc hden (show (0:ℝ)<2 by norm_num)
    have he : 12*U^3*(2:ℝ)^4 = 192*U^3 := by ring
    simpa only [he,A,a] using h
  have hLow : (1/(192*U^3))*E ≤ x*deriv (logDiscrepancy G q (D+1)) x := calc
    _ ≤ (A*a)*E := mul_le_mul_of_nonneg_right hAS hS0
    _ = A*(a*E) := mul_assoc _ _ _
    _ ≤ A*gibbsMean G x (fun M => graphSlack G M h) :=
      mul_le_mul_of_nonneg_left (gibbs_graphSlack_ge_isolate G hx.le hh ha) (by dsimp [A]; positivity)
    _ = _ := hDer.symm
  have H : E ≤ (x*deriv (logDiscrepancy G q (D+1)) x)*(192*U^3) := by
    apply (div_le_iff₀ (by positivity)).mp
    rwa [one_div,mul_comm,← div_eq_mul_inv] at hLow
  calc
    _ ≤ 2*E := hI
    _ ≤ 2*((x*deriv (logDiscrepancy G q (D+1)) x)*(192*U^3)) :=
      mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _ := by ring

theorem highActivity_weightedFree_le {q D : ℕ} (hD : 0 < D)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x U B : ℝ} (hU : 1 ≤ U) (hx : 0 < x)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1)/U)
    (hB : 0 ≤ B) (f : V → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hfB : ∀ v, f v ≤ B) :
    gibbsMean G x (weightedFreeCount f) ≤ (∑ v, f v)/x +
      B*(384*U^3*(x*deriv (logDiscrepancy G q (D+1)) x)) :=
  (gibbsMean_weightedFree_le G hx f hf0 hfB).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (highActivity_isolated_le G hD hn hreg hU hx hxL hxU) hB) _)

theorem highActivity_vacancyMean_le {q D : ℕ} (hD : 0 < D)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x U : ℝ} (hU : 1 ≤ U) (hx : 0 < x)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1)/U)
    (S : Finset V) (hS : S.card ≤ 2*(D+1)) :
    vacancyMean G x S ≤ 2*U + 384*U^3*(x*deriv (logDiscrepancy G q (D+1)) x) := by
  have hU0 : 0 < U := by linarith only [hU]
  have H' := (div_le_iff₀ hU0).mp hxL
  have hSR : (S.card:ℝ) ≤ 2*((D:ℝ)+1) := by exact_mod_cast hS
  have HS : (S.card:ℝ)/x ≤ 2*U := (div_le_iff₀ hx).mpr (by linarith only [H',hSR])
  exact (vacancyMean_le_isolated G hx S).trans
    (add_le_add HS (highActivity_isolated_le G hD hn hreg hU hx hxL hxU))

#print axioms highActivity_weightedFree_le
#print axioms highActivity_vacancyMean_le

end KiwiLean.R552
