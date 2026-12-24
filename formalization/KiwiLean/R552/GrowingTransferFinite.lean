import KiwiLean.R552.GrowingTransferCore
import KiwiLean.R552.GraphTiltTransfer

/-! # The uniform growing-defect transfer for actual finite graphs -/

set_option autoImplicit false

open Set Finset Filter Polynomial SimpleGraph
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def transferDefectBase (s : ℕ) : ℝ := (1+(s:ℝ))^((1:ℝ)/64)

theorem transferDefectBase_pow (s : ℕ) : (transferDefectBase s)^64 = 1+(s:ℝ) := by
  unfold transferDefectBase
  rw [← Real.rpow_natCast _ 64,← Real.rpow_mul (by positivity)]
  norm_num

theorem transferDefectBase_pos (s : ℕ) : 0 < transferDefectBase s := by
  unfold transferDefectBase
  positivity

structure BlockTransferData (q d k s : ℕ) where
  x : ℝ
  rates : Multiset ℝ
  x_pos : 0 < x
  rates_pos : ∀ a ∈ rates, 0 < a
  rates_card : rates.card = q*d
  polynomial : realMatchingPolynomial (blockGraph q d) = ratePolynomial rates
  mean : tiltedMean rates x = k
  variance_lo : (k:ℝ)*(s:ℝ)/(3*(q:ℝ)*d) ≤ tiltedVariance rates x
  variance_hi : tiltedVariance rates x ≤ (s:ℝ)
  activity_1 : 1/(12*(d:ℝ)) ≤ x
  activity_2 : (d:ℝ)/(12*(1+(s:ℝ))^2) ≤ x

theorem exists_blockTransferData {q d k s : ℕ} (hq : 0 < q) (hd : 0 < d)
    (h12 : q*d ≤ 12*k) (hks : k+s=q*d) (hs : 0 < s) :
    Nonempty (BlockTransferData q d k s) := by
  have hk : k < q*d := by omega
  have hS : q*d-k=s := by omega
  obtain ⟨x,p,hx,hp,hpc,hP,hK,hL,hU,hA,hB⟩ :=
    exists_block_reference_tilt_of_factor hq hd (L := 12) (by norm_num) h12 hk
  rw [hS] at hL hU hA
  norm_num only [Nat.cast_ofNat] at hA hB
  exact ⟨⟨x,p,hx,hp,hpc,hP,hK,hL,hU,hB,hA⟩⟩

private theorem matchCoeff_real {W : Type*} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    (realMatchingPolynomial H).coeff k = (matchingCount H k:ℝ) := by
  rw [realMatchingPolynomial_eq_map,coeff_map,coeff_matchingPolynomial]
  rfl

private theorem matchingCoeff_strict_of_tilted {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q d k : ℕ} {p r : Multiset ℝ} (hp : realMatchingPolynomial G = ratePolynomial p)
    (hr : realMatchingPolynomial (blockGraph q d) = ratePolynomial r)
    (hp₀ : ∀ a∈p, 0≤a) (hr₀ : ∀ a∈r, 0≤a) {x : ℝ} (hx : 0 < x)
    (hS : Real.exp (-logRateGap p r x)*(bernoulliPGF (tiltedRates p x)).coeff k <
      (bernoulliPGF (tiltedRates r x)).coeff k) :
    matchingCount G k < matchingCount (blockGraph q d) k := by
  let P := realMatchingPolynomial G
  let Q := realMatchingPolynomial (blockGraph q d)
  have he (S : ℝ[X]) (a : Multiset ℝ) (hSa : S = ratePolynomial a) (ha : ∀ c ∈ a, 0 ≤ c) :
      (bernoulliPGF (tiltedRates a x)).coeff k = S.coeff k*x^k/S.eval x := by
    rw [← tiltedPoly_ratePolynomial a ha hx.le,← hSa,coeff_tiltedPoly]
  have hP : 0 < P.eval x := matchValue_pos G hx.le
  have hQ : 0 < Q.eval x := matchValue_pos (blockGraph q d) hx.le
  rw [he P p hp hp₀,he Q r hr hr₀] at hS
  have hD : Real.exp (-logRateGap p r x) = P.eval x/Q.eval x := by
    rw [logRateGap,← hp,← hr,neg_sub,Real.exp_sub,Real.exp_log hP,Real.exp_log hQ]
  rw [hD,show P.eval x/Q.eval x*(P.coeff k*x^k/P.eval x) = P.coeff k*x^k/Q.eval x by
    field_simp [hP.ne',hQ.ne']] at hS
  have hC := lt_of_mul_lt_mul_right ((div_lt_div_iff_of_pos_right hQ).mp hS) (pow_pos hx _).le
  change P.coeff k < Q.coeff k at hC
  dsimp only [P,Q] at hC
  rw [matchCoeff_real,matchCoeff_real] at hC
  exact_mod_cast hC

theorem BlockTransferData.gap_small_of_tie {q d k s A : ℕ}
    (W : BlockTransferData q d k s) (G : SimpleGraph (BlockVertices q d))
    (hq : 0 < q) (hd : 0 < d) (hk : 0 < k) (hs : 0 < s) (h12 : q*d ≤ 12*k)
    (hks : k+s=q*d) (hreg : G.IsRegularOfDegree d)
    (hTie : matchingCount (blockGraph q d) k ≤ matchingCount G k)
    (hA : AdmissibleTransfer A (transferDefectBase s)) :
    logDiscrepancy G q d W.x < 1/(transferDefectBase s)^A := by
  classical
  let t := transferDefectBase s
  have h_t := transferDefectBase_pow s
  have hkM : k ≤ q*d := by omega
  have hOrder : Fintype.card (BlockVertices q d) = 2*q*d := by
    simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  obtain ⟨p,hpc,hp₀,hP⟩ := exists_padded_matching_rates G (M := q*d) (by rw [hOrder,mul_assoc])
  have hEq := logRateGap_eq_logDiscrepancy G hP W.polynomial
  have hD (y : ℝ) (hy : 0 < y) : 0 ≤ logRateGap p W.rates y := by
    rw [hEq]
    exact logDiscrepancy_nonneg G hd hOrder hreg hy.le
  have hMon : MonotoneOn (logRateGap p W.rates) (Ici 0) := by
    rw [hEq]
    exact logDiscrepancy_mono G hd hOrder hreg
  have hq₀ (a : ℝ) (ha : a ∈ W.rates) : 0 ≤ a := (W.rates_pos a ha).le
  have hMean (y : ℝ) (hy : 0 < y) : tiltedMean p y ≤ tiltedMean W.rates y :=
    tiltedMean_le_of_regular G hd hOrder hreg hP W.polynomial hp₀ hq₀ hy
  have h1s : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hL : t^64/72 ≤ tiltedVariance W.rates W.x := by
    calc
      _ = (1+(s:ℝ))/72 := by rw [h_t]
      _ ≤ (s:ℝ)/36 := by linarith only [h1s]
      _ ≤ (k:ℝ)*(s:ℝ)/(3*(q:ℝ)*d) := by
        have hKD : (q:ℝ)*d ≤ 12*(k:ℝ) := by exact_mod_cast h12
        apply (le_div_iff₀ (by positivity : 0 < 3*(q:ℝ)*d)).mpr
        have H := mul_le_mul_of_nonneg_right hKD (Nat.cast_nonneg s : 0 ≤ (s:ℝ))
        linarith only [H]
      _ ≤ _ := W.variance_lo
  have hU : tiltedVariance W.rates W.x ≤ t^64 := by
    rw [h_t]
    linarith only [W.variance_hi]
  have hVac : tiltedVacancies W.rates W.x ≤ t^64 := by
    rw [h_t,tiltedVacancies,W.rates_card,W.mean]
    have h : (k:ℝ)+(s:ℝ)=(q:ℝ)*d := by exact_mod_cast hks
    push_cast
    linarith only [h]
  by_contra! h
  change 1/t^A ≤ logDiscrepancy G q d W.x at h
  rw [← hEq] at h
  have hStrict := rateGap_tilted_coeff_strict p W.rates hp₀ W.rates_pos
    (hpc.trans W.rates_card.symm) W.x_pos hA hk (by rw [W.rates_card]; exact hkM) W.mean
    hL hU hVac hD hMon hMean h
  exact (not_lt_of_ge hTie) (matchingCoeff_strict_of_tilted G hP W.polynomial hp₀ hq₀ W.x_pos hStrict)


#print axioms BlockTransferData.gap_small_of_tie
end KiwiLean.R552

