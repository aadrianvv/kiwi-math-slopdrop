import KiwiLean.R552.FixedDefectGap

/-!
# An unconditional real discrepancy bound at fixed defect

A competing coefficient gives a single-term lower bound on the reversed
graph polynomial. The reversed reference value and reference coefficient
both have finite positive limits for fixed q and s. No edit distance or
geometric stability assumption is used.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Polynomial
open scoped Topology Nat
namespace KiwiLean.R552
open Profile

variable {q d s : ℕ}

private lemma competitor_term {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : 0 < d) (ho : Fintype.card V = 2*q*d) (hs : s ≤ q*d)
    (hv : matchingCount (blockGraph q d) (q*d-s) ≤ matchingCount G (q*d-s))
    {t : ℝ} (ht : 0 < t) :
    blockMass q d s * t^(2*s) ≤ normalized q d (matchingPolynomial G) t := by
  classical
  have hdeg : (matchingPolynomial G).natDegree ≤ q*d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_matchingPolynomial]
    exact matchingCount_eq_zero_of_card_lt _ (by rw [ho,Nat.mul_assoc]; omega)
  rw [normalized_expansion hd hdeg ht,← normalizedCoeff_block q d s hs]
  refine le_trans ?_ (single_le_sum (f := fun b =>
    normalizedCoeff q d b (matchingPolynomial G) * t^(2*b))
    (fun b _ => by unfold normalizedCoeff; positivity) (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rw [matchingCount_blockGraph] at hv
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [normalizedCoeff,normalizedCoeff,coeff_matchingPolynomial]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by positivity)) (by positivity)

private lemma normalized_gap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    logDiscrepancy G q d (d/t^2) = Real.log (series d t ^ q) -
      Real.log (normalized q d (matchingPolynomial G) t) := by
  let c := (t^2 / (d:ℝ))^(q*d) / (d ! : ℝ)^q
  have hc : 0 < c := by dsimp [c]; positivity
  have he (P : ℕ[X]) : normalized q d P t = c * value P (d/t^2) := by
    rw [normalized]
    unfold c
    ring
  have hn := he (matchingPolynomial (blockGraph q d))
  rw [value_matching,matchingPolynomial_blockGraph,normalized_block hd q ht] at hn
  rw [logDiscrepancy,hn,he,value_matching,Real.log_mul hc.ne' (matchValue_pos _ (by positivity)).ne',
    Real.log_mul hc.ne' (matchValue_pos _ (by positivity)).ne']
  ring

theorem fixed_defect_bounded {W : ℕ → Type*} [∀ n, Fintype (W n)]
    {q s : ℕ} [NeZero q] {d : ℕ → ℕ} (H : ∀ n, SimpleGraph (W n))
    (hd : Tendsto d atTop atTop)
    (ho : ∀ᶠ n in atTop, Fintype.card (W n) = 2*q*d n)
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (H n) (q*d n-s)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, logDiscrepancy (H n) q (d n) (q*(d n : ℝ)) ≤ C := by
  have hq : 0 < q := NeZero.pos q
  let t := Real.sqrt ((q:ℝ)⁻¹)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t^2 = (q:ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  let a := mass (0 : Fin q → ℕ) s
  have ha : 0 < a := mass_pos _ _
  let b := bessel 0 t ^ q
  have hb : 0 < b := pow_pos (bessel_pos ht _) _
  refine ⟨Real.log (b+1) - Real.log ((a/2)*t^(2*s)),?_⟩
  have hv₁ := ((blockMass_limit q s).comp hd).eventually_const_lt (show a/2 < a by linarith)
  have hv₂ := (((series_limit ht).comp hd).pow q).eventually_lt_const (show b < b+1 by linarith)
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_ge_atTop s),ho,hv,hv₁,hv₂] with n hn hs ho' hv' h1 h2
  have he := competitor_term (H n) hn ho' (hs.trans (Nat.le_mul_of_pos_left _ hq)) hv' ht
  have hp : 0 < series (d n) t ^ q := by
    rw [← normalized_block hn q ht,← matchingPolynomial_blockGraph,normalized,value_matching]
    have := matchValue_pos (blockGraph q (d n)) (show (0:ℝ) ≤ d n/t^2 by positivity)
    positivity
  have hD := normalized_gap (q := q) (H n) hn ht
  rw [ht',div_inv_eq_mul,mul_comm (d n:ℝ)] at hD
  rw [hD]
  exact sub_le_sub (Real.log_le_log hp h2.le) (Real.log_le_log (by positivity)
    ((mul_le_mul_of_nonneg_right h1.le (by positivity)).trans he))

#print axioms fixed_defect_bounded
end KiwiLean.R552
