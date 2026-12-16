import KiwiLean.R552.Occupancy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Picking a mesoscopic activity by the log-scale mean value theorem -/

set_option autoImplicit false

open Set
open scoped BigOperators Topology Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_log_discrepancy_derivative (q d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Ioo a b, x*deriv (logDiscrepancy G q d) x =
      (logDiscrepancy G q d b-logDiscrepancy G q d a)/(Real.log b-Real.log a) := by
  let f (t : ℝ) := logDiscrepancy G q d (Real.exp t)
  let f' (t : ℝ) := Real.exp t * deriv (logDiscrepancy G q d) (Real.exp t)
  have he (t : ℝ) : HasDerivAt f (f' t) t := by
    have H := logDiscrepancy_hasDerivAt G q d (Real.exp_pos t).le
    have hh := H.comp t (Real.hasDerivAt_exp t)
    simpa only [f,f',Function.comp_def,H.deriv,mul_comm] using hh
  have hc : ContinuousOn f (Icc (Real.log a) (Real.log b)) :=
    fun t _ => (he t).continuousAt.continuousWithinAt
  have hL : Real.log a < Real.log b := Real.log_lt_log ha hab
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f f' hL hc (fun t _ => he t)
  have hB : 0 < b := ha.trans hab
  have hA' : Real.exp (Real.log a) < Real.exp t := Real.exp_lt_exp.mpr ht.1
  have hB' : Real.exp t < Real.exp (Real.log b) := Real.exp_lt_exp.mpr ht.2
  rw [Real.exp_log ha] at hA'
  rw [Real.exp_log hB] at hB'
  exact ⟨Real.exp t,⟨hA',hB'⟩,by simpa only [f,f',Real.exp_log ha,Real.exp_log hB] using ht'⟩

/-- All the protocol hypotheses for the vacancy and slope bounds hold
at the chosen activity for sufficiently large d. The normalization is
the discrepancy at x=qd, whose boundedness is proved from the assumed
coefficient violation in ABSOLUTE §0. -/
theorem exists_mesoscopic_activity {q d : ℕ} (hq : 0 < q) (hD : 24^4 ≤ d)
    (hn : Fintype.card V = 2*q*d) (hreg : G.IsRegularOfDegree d) :
    ∃ x τ : ℝ,
      0 < x ∧ x ≤ 1/24 ∧ 0 < τ ∧ τ/d ≤ 1/4 ∧ x*τ^2 = d ∧ (d:ℝ) ≤ τ^2 ∧
        x ∈ Ioo (Real.sqrt (d:ℝ))⁻¹ (Real.sqrt (Real.sqrt (d:ℝ)))⁻¹ ∧
        0 ≤ x*deriv (logDiscrepancy G q d) x ∧
        x*deriv (logDiscrepancy G q d) x ≤
          4*logDiscrepancy G q d ((q:ℝ)*d)/Real.log d := by
  have hdN : 0 < d := by omega
  have hd : (0:ℝ) < d := by exact_mod_cast hdN
  have hd1 : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hD' : (24:ℝ)^4 ≤ d := by exact_mod_cast hD
  let s := Real.sqrt (d:ℝ)
  let t := Real.sqrt s
  let a := s⁻¹
  let b := t⁻¹
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hss : s^2 = (d:ℝ) := Real.sq_sqrt hd.le
  have htt : t^2 = s := Real.sq_sqrt hs.le
  have hs24 : (24:ℝ)^2 ≤ s := (Real.le_sqrt (by norm_num) hd.le).mpr
    (by simpa only [← pow_mul,show (2:ℕ)*2 = 4 by norm_num] using hD')
  have ht24 : (24:ℝ) ≤ t := (Real.le_sqrt (by norm_num) hs.le).mpr hs24
  have hts : t < s := by
    have H := mul_lt_mul_of_pos_left (show 1 < t by linarith only [ht24]) ht
    rwa [mul_one,← pow_two,htt] at H
  have ha : 0 < a := inv_pos.mpr hs
  have hab : a < b := inv_strictAnti₀ ht hts
  have hb : 0 < b := inv_pos.mpr ht
  have hbU : b ≤ 1/24 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ht24
  obtain ⟨x,hxBand,hxE⟩ := exists_log_discrepancy_derivative G q d ha hab
  have hx : 0 < x := ha.trans hxBand.1
  have hxU : x ≤ 1/24 := hxBand.2.le.trans hbU
  let τ := Real.sqrt ((d:ℝ)/x)
  have hτ : 0 < τ := Real.sqrt_pos.mpr (div_pos hd hx)
  have hτsq : τ^2 = (d:ℝ)/x := Real.sq_sqrt (div_nonneg hd.le hx.le)
  have hm : x*τ^2 = (d:ℝ) := by rw [hτsq]; field_simp [hx.ne']
  have hτd : (d:ℝ) ≤ τ^2 := by
    rw [← hm]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith only [hxU] : x ≤ 1) (sq_nonneg τ)
  have hdx : (16:ℝ) ≤ d*x := calc
    _ ≤ s := by linarith only [hs24]
    _ = (d:ℝ)*a := by dsimp [a]; rw [← hss]; field_simp [hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hxBand.1.le hd.le
  have hτU : τ/d ≤ 1/4 := by
    rw [div_le_iff₀ hd]
    have HH : τ ≤ (d:ℝ)/4 := by
      apply le_of_not_gt
      intro hbad
      have hh := pow_lt_pow_left₀ hbad (by positivity : 0 ≤ (d:ℝ)/4) (by norm_num : (2:ℕ) ≠ 0)
      have hh' := mul_lt_mul_of_pos_left hh hx
      have hI := mul_le_mul_of_nonneg_right hdx hd.le
      nlinarith only [hh',hm,hI]
    linarith only [HH]
  have hlog : Real.log b-Real.log a = Real.log d/4 := by
    dsimp [a,b,t,s]
    simp only [Real.log_inv,Real.log_sqrt hd.le,Real.log_sqrt (Real.sqrt_nonneg _)]
    ring
  have hL : 0 < Real.log (d:ℝ) := Real.log_pos hd1
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hB : b ≤ (q:ℝ)*d := calc
    _ ≤ 1/24 := hbU
    _ ≤ (d:ℝ) := by linarith only [hd1]
    _ = 1*(d:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hqR hd.le
  have H := logDiscrepancy_mono G hdN hn hreg (show b ∈ Ici (0:ℝ) from hb.le)
    (show (q:ℝ)*d ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (by positivity)) hB
  have hDa := logDiscrepancy_nonneg G hdN hn hreg ha.le
  have hDer : 0 ≤ x*deriv (logDiscrepancy G q d) x := by
    rw [(logDiscrepancy_hasDerivAt G q d hx.le).deriv]
    exact mul_nonneg hx.le (sub_nonneg.mpr (matchDerivative_ratio_le G hdN hn hreg hx))
  refine ⟨x,τ,hx,hxU,hτ,hτU,hm,hτd,hxBand,hDer,?_⟩
  rw [hxE,hlog]
  calc
    _ ≤ logDiscrepancy G q d ((q:ℝ)*d)/(Real.log d/4) :=
      div_le_div_of_nonneg_right (by linarith only [H,hDa]) (by positivity)
    _ = _ := by ring

#print axioms exists_mesoscopic_activity

end KiwiLean.R552
