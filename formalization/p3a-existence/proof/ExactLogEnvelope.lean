import QuotientTaylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

theorem abs_log_of_two_sided_power_bounds (a K c g : ℝ) (N M : ℕ)
    (ha : 0 < a) (hK : 0<K) (hc : 0<c) (hg : 0<g) (hg1 : g≤1)
    (hlo : c*g^M ≤ a) (hhi : a ≤ K*(g⁻¹)^N) :
    |Real.log a| ≤ |Real.log c| + |Real.log K| +(M+N : ℕ) * Real.log (g⁻¹) := by
  have H := Real.log_le_log (mul_pos hc (pow_pos hg _)) hlo
  have HH := Real.log_le_log ha hhi
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hg.ne'), Real.log_pow] at H
  rw [Real.log_mul hK.ne' (pow_ne_zero _ (inv_ne_zero hg.ne')),
    Real.log_pow, Real.log_inv] at HH
  have hglog : Real.log g ≤ 0 := Real.log_nonpos hg.le hg1
  rw [abs_le, Real.log_inv, Nat.cast_add]
  constructor <;> nlinarith [neg_abs_le (Real.log c),le_abs_self (Real.log K),
    abs_nonneg (Real.log c),abs_nonneg (Real.log K)]

/-- Bounds for the particular analytic quotient supplied by cyclotomic reduction. -/
theorem reduced_quotient_log_envelope {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0<w i) (A : Set ℕ) (U R : ℤ[X]) (H : ℂ → ℂ)
    (hU0 : U.coeff 0=1) (hR0 : R.coeff 0=1)
    (hnz : ∀ z, ‖z‖<1 → H z≠0)
    (hF : ∀ z, ‖z‖<1 → evalAbsSeries (characteristicSeries A) z = U.eval₂ (algebraMap ℤ ℂ) z * H z)
    (hE : ∀ z, ‖z‖<1 → (1-z)*(∏ i,H (z^w i)) = R.eval₂ (algebraMap ℤ ℂ) z) :
    ∃ r K L : ℝ, 0≤r ∧ r<1 ∧ 0≤K ∧ 0≤L ∧
      ∀ z, r≤‖z‖ → ‖z‖<1 → |Real.log ‖H z‖|≤K+L*Real.log ((1-‖z‖)⁻¹) := by
  let f := algebraMap ℤ ℂ
  have hnonzero (U : ℤ[X]) (h : U.coeff 0 = 1) : U.map f ≠ 0 := by
    intro he
    have H := congrArg (fun P : ℂ[X] => P.coeff 0) he
    rw [Polynomial.coeff_map,h,map_one,Polynomial.coeff_zero] at H
    exact one_ne_zero H
  have hHprod (z : ℂ) (hz : ‖z‖<1) :
      evalAbsSeries (characteristicSeries A) z = (U.map f).eval z * H z := by
    rw [eval_map]
    exact hF z hz
  obtain ⟨r₀,hr₀0,hr₀,hup⟩ :=
    characteristic_quotient_upper A (U.map f) (hnonzero U hU0) H hHprod
  let K := ‖(U.map f).leadingCoeff‖⁻¹
  let d := (U.map f).natDegree+1
  have hK : 0<K := inv_pos.mpr (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (hnonzero U hU0)))
  have he (z : ℂ) (hz : ‖z‖<1) : (1-z)*(∏ i,H (z^w i)) = (R.map f).eval z := by
    rw [eval_map]
    exact hE z hz
  obtain ⟨r₁,c,m,hr₁0,hr₁,hc,hlo⟩ :=
    quotient_radial_lower w hw H (R.map f) (hnonzero R hR0) he r₀ hr₀ K hK d hup
  let r := max r₀ r₁
  refine ⟨r, |Real.log c|+|Real.log K|, (m+d : ℕ), hr₀0.trans (le_max_left _ _),
    max_lt hr₀ hr₁, by positivity, by positivity, ?_⟩
  intro z hr hz
  exact abs_log_of_two_sided_power_bounds ‖H z‖ K c (1-‖z‖) d m
    (norm_pos_iff.mpr (hnz _ hz)) hK hc (sub_pos.mpr hz) (by linarith [norm_nonneg z])
    (hlo z ((le_max_right _ _).trans hr) hz) (hup z ((le_max_left _ _).trans hr) hz)

/-- The actual ordered-count problem gives one analytic quotient whose
Taylor coefficients are the integral formal quotient's coefficients, and
whose log-modulus is uniformly at most logarithmic near the boundary. -/
theorem normalized_counts_analytic_log_envelope {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0 < C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    ∃ (H : ℂ → ℂ) (B : PowerSeries ℤ) (r K L : ℝ),
      0 ≤ r ∧ r<1 ∧ 0≤K ∧ 0≤L ∧ H 0=1 ∧
      (∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ H z≠0 ∧
        Summable (fun n => ‖evalTerm B z n‖) ∧ H z = evalAbsSeries B z) ∧
      (∀ z, r ≤ ‖z‖ → ‖z‖<1 → |Real.log ‖H z‖| ≤ K+L*Real.log ((1-‖z‖)⁻¹)) := by
  classical
  obtain ⟨U,R,H,B,hU0,hR0,_,hH0,hB0,hBprod,hBweighted,_,hH,_⟩ :=
    normalized_counts_cyclotomic_reduction w hw A hA N C hc hcount
  obtain ⟨r,K,L,hr0,hr1,hK,hL,hb⟩ := reduced_quotient_log_envelope w hw A U R H hU0 hR0
    (fun z hz => (hH z hz).2.1) (fun z hz => (hH z hz).2.2.1) (fun z hz => (hH z hz).2.2.2)
  refine ⟨H,B,r,K,L,hr0,hr1,hK,hL,hH0,?_,hb⟩
  intro z hz
  exact ⟨(hH z hz).1,(hH z hz).2.1, analytic_quotient_eval_integral_series A U B H hU0 hB0
    hBprod (fun z hz => ⟨(hH z hz).1,(hH z hz).2.2.1⟩) z hz⟩

#print axioms normalized_counts_analytic_log_envelope
end KiwiLean.P3a
