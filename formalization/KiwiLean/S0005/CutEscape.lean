import KiwiLean.S0005.CutStopping

/-! # A logarithmic lower bound on avoidance of a disk after a past event

At an observed visit to the disk the heat potential exceeds a fixed
threshold. Subtracting the potential from this threshold gives a test
whose expectation increases with time. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ] {a b s t T r k M : ℝ} {A : Set Ω}

theorem pot_decreases (h : Brownian μ W) (ha : 0 < a) (hb : a ≤ b-t)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (p : Past W s A) :
    ∫ ω in A, pot a (b-t) (W t ω) ∂μ ≤ ∫ ω in A, pot a (b-s) (W s ω) ∂μ := by
  rw [pot_test h ha hb hs hst ht p,show b-t+(t-s) = b-s by ring]
  have e : a ≤ a+(t-s) := by linarith
  have f : a+(t-s) ≤ b-s := by linarith
  refine setIntegral_mono_on (pot_int (ha.trans_le e) f (h.at_meas s)).integrableOn
    (pot_int ha (e.trans f) (h.at_meas s)).integrableOn (p.meas h) fun ω _ => ?_
  unfold pot
  rw [← intervalIntegral.integral_add_adjacent_intervals (heat_on ha e (W s ω))
    (heat_on (ha.trans_le e) f (W s ω))]
  exact le_add_of_nonneg_left (pot_nonneg ha e _)

theorem escape_integral (h : Brownian μ W) (ha : 0 < a) (hb : a ≤ b-T)
    (hs : s ∈ Icc 0 T) (ht : T ≤ 1) (p : Past W s A)
    {S : Set ℝ} (hc : S.Countable) (sub : S ⊆ Icc s T)
    (hM : M ≤ log ((b-T)/a) - r/(2*a)) :
    ∫ ω in A, M - pot a (b-s) (W s ω) ∂μ ≤ μ.real (A ∩ away W r S) * M := by
  let F (u : ℝ) (ω : Ω) := M - pot a (b-u) (W u ω)
  have bd (u : ℝ) (l : u ≤ T) : a ≤ b-u := hb.trans (sub_le_sub_left l b)
  have int (u : ℝ) (l : u ≤ T) : Integrable (F u) μ :=
    (integrable_const M).sub (pot_int ha (bd u l) (h.at_meas u))
  have neg (u : ℝ) (hu : u ∈ Icc 0 T) (ω : Ω) (lo : ‖W u ω‖^2 < r) : F u ω ≤ 0 := by
    apply sub_nonpos.mpr
    have low := pot_lower ha (bd u hu.2) (z:=W u ω) (k:=r/2) (by linarith)
    rw [div_div] at low
    have l := Real.log_le_log (div_pos (ha.trans_le hb) ha)
      (div_le_div_of_nonneg_right (sub_le_sub_left hu.2 b) ha.le)
    exact hM.trans ((sub_le_sub l le_rfl).trans low)
  apply countable_test h p hc
  intro D hD
  refine finite_test h (fun u hu => int u hu.2) ?_ neg
    (fun u hu ω => sub_le_self _ (pot_nonneg ha (bd u hu.2) _)) p hs D (hD.trans sub)
  intro u v hu huv hv B q
  unfold F
  rw [integral_sub (integrable_const _)
      (pot_int ha (bd u (huv.le.trans hv)) (h.at_meas u)).integrableOn,
    integral_sub (integrable_const _) (pot_int ha (bd v hv) (h.at_meas v)).integrableOn]
  exact sub_le_sub_left (pot_decreases h ha (bd v hv) hu huv (hv.trans ht) q) _

theorem escape_bound (h : Brownian μ W) (ha : 0 < a) (hb : a ≤ b-T)
    (hs : s ∈ Icc 0 T) (ht : T ≤ 1) (p : Past W s A)
    {S : Set ℝ} (hc : S.Countable) (sub : S ⊆ Icc s T)
    (hM : M ≤ log ((b-T)/a) - r/(2*a))
    (hk : 0 ≤ k) (start : ∀ ω ∈ A, 2*k ≤ ‖W s ω‖^2) :
    μ.real A * (M - log ((b-s+k)/(a+k))) ≤ μ.real (A ∩ away W r S) * M := by
  have bds : a ≤ b-s := hb.trans (sub_le_sub_left hs.2 b)
  apply le_trans _ (escape_integral h ha hb hs ht p hc sub hM)
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _).integrableOn
    ((integrable_const M).sub (pot_int ha bds (h.at_meas s))).integrableOn (p.meas h)
  exact fun ω hw => sub_le_sub_left (pot_upper ha bds hk (start ω hw)) _

#print axioms escape_bound
end KiwiLean.S0005.Cut
