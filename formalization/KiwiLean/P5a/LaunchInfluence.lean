import KiwiLean.P5a.LaunchSignedRisk
import KiwiLean.P5a.LaunchSafe

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical Topology

variable {d δ C τ : ℝ} {w : ℕ → Bool}

/-- The integrable envelope required of the biased proposal law. -/
def envelope (p : Proposal) := (1+p.1)*(1+p.2)*(1+min p.1 p.2)

def excess (d : ℝ) := {p : Proposal | d < max p.1 p.2}

theorem excess_meas (d : ℝ) : MeasurableSet (excess d) :=
  measurableSet_lt measurable_const (measurable_fst.max measurable_snd)

theorem envelope_pos (hp : live p) : 0 < envelope p :=
  mul_pos (mul_pos (add_pos one_pos hp.1) (add_pos one_pos hp.2))
    (add_pos one_pos (lt_min hp.1 hp.2))

theorem cap_scale (hr : 1 ≤ R) {a : ℝ} (ha : 0 < a) :
    (2+2*a/R)*cap R a ≤ 6*(1+a) ∧ (2+a/R)*cap R a ≤ 4*(1+a) := by
  have hr' : 0 < R := by linarith
  have h₁ : cap R a ≤ 1+a := min_le_left _ _
  have h₂ : cap R a ≤ 2*R := min_le_right _ _
  have h₃ : a/R*cap R a ≤ 2*a := by
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ a/R)).trans_eq ?_
    field_simp
  rw [mul_div_assoc]
  constructor <;> linarith

theorem ordered_rate (hr : 1 ≤ R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    (2+(a+b)/R)*(2+b/R)^2*(cap R a*cap R b) ≤ 48*((1+a)*(1+b)*(1+b)) := by
  have hr' : 0 < R := by linarith
  have h₁ : (2+(a+b)/R)*cap R a ≤ 6*(1+a) :=
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (div_le_div_of_nonneg_right
      (show a+b ≤ 2*a by linarith) hr'.le)) (one_pos.trans_le (cap_one hr ha)).le).trans
        (cap_scale hr ha).1
  have h₂ := (cap_scale hr hb).2
  have h₃ : 2+b/R ≤ 2*(1+b) := by
    have hh : b/R ≤ b := (div_le_iff₀ hr').mpr (by nlinarith)
    linarith
  have hn := one_pos.trans_le (cap_one hr hb)
  calc
    _ = ((2+(a+b)/R)*cap R a) * ((2+b/R)*cap R b) * (2+b/R) := by ring
    _ ≤ (6*(1+a))*(4*(1+b))*(2*(1+b)) :=
      mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
        (by positivity) (by positivity)
    _ = _ := by ring

theorem weighted_rate (hr : 1 ≤ R) (hp : live p) :
    (2+(p.1+p.2)/R)*(2+min p.1 p.2/R)^2*rate R p ≤ 48*envelope p := by
  unfold rate envelope
  rcases le_total p.2 p.1 with h|h
  · rw [min_eq_right h]
    exact ordered_rate hr hp.1 hp.2 h
  · rw [min_eq_left h,add_comm p.1 p.2,mul_comm (cap R p.1) (cap R p.2),
      mul_comm (1+p.1) (1+p.2)]
    exact ordered_rate hr hp.2 hp.1 h

theorem weighted_count (hr : 1 ≤ R) (hp : live p) (hC : 0 ≤ C)
    (hc : controlled R d C N k w) :
    (∑ u ∈ Finset.Ioo k N, (threat R d N w k u).indicator (rate R) p) ≤
      48*C * (excess d).indicator envelope p := by
  by_cases h : p ∈ excess d
  · rw [indicator_of_mem h]
    simp only [indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hc p hp) (rate_nonneg hr hp)).trans ?_
    have he := mul_le_mul_of_nonneg_left (weighted_rate hr hp) hC
    convert! he using 1 <;> ring
  · have hn (u : ℕ) : p ∉ threat R d N w k u := fun hh => h hh.1
    simp [h,hn]

theorem total_risk (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p) (hi : Integrable envelope π)
    (hC : 0 ≤ C) (hc : controlled R d C N k w) :
    (∑ u ∈ Finset.Ioo k N, risk π R (threat R d N w k u)) ≤
      48*C * ∫ p, (excess d).indicator envelope p ∂π := by
  have hj (u : ℕ) (_ : u ∈ Finset.Ioo k N) :=
    (rate_int hr hp).indicator (threat_meas R d N w k u)
  unfold risk
  rw [← integral_finsetSum _ hj,← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ hj)
    ((hi.indicator (excess_meas d)).const_mul _) (hp.mono fun _ hl =>
      weighted_count hr hl hC hc)

omit [IsProbabilityMeasure π] in
theorem tail_limit (hp : ∀ᵐ p ∂π, live p) (hi : Integrable envelope π)
    (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => ∫ p, (excess (δ*R)).indicator envelope p ∂π) atTop (𝓝 0) := by
  have hm (R : ℝ) := (hi.indicator (excess_meas (δ*R))).aestronglyMeasurable
  have hb (R : ℝ) : ∀ᵐ p ∂π, ‖(excess (δ*R)).indicator envelope p‖ ≤ envelope p := by
    filter_upwards [hp] with p h
    have he := (envelope_pos h).le
    by_cases hw : p ∈ excess (δ*R)
    · rw [indicator_of_mem hw,Real.norm_of_nonneg he]
    · rw [indicator_of_notMem hw,norm_zero]
      exact he
  have hl (p : Proposal) :
      Tendsto (fun R : ℝ => (excess (δ*R)).indicator envelope p) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max p.1 p.2 / δ)] with R hR
    have hle : max p.1 p.2 ≤ δ*R := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp hR
    have hh : p ∉ excess (δ*R) := not_lt.mpr hle
    exact (indicator_of_notMem hh _).symm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0:ℝ)) envelope (Eventually.of_forall hm) (Eventually.of_forall hb) hi
    (ae_of_all _ hl)

end
end KiwiLean.P5a.Crossing.Dual.Launch