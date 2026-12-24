import KiwiLean.R007.StartPrice

/-! # Exact logarithmic exponents for graphicality and domination by the conjugate

Both limits use the rate of the same stationary cusp process. The
graphical limit runs along even sizes and the conjugate limit along all
sizes. These are log rates. No partition prefactor is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real Switch Switch.Low
open scoped ENNReal NNReal Classical Topology

theorem robust_fraction (n : ℕ) :
    fraction n (gapTests id) = robustCount n / SideCLT.partCount n := by
  rw [fraction,robustCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [yes]

theorem stationary_lower {θ D : ℝ} (hθ : 0 < θ) (hD : 0 < D) (pref : StationaryPrefactor θ D)
    {σ : ℝ} (hσ : θ/2 < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (conjugateProbability n).toReal) atTop atTop ∧
    Tendsto (fun n : ℕ => (↑(2*n:ℕ):ℝ)^σ * (graphicalProbability (2*n)).toReal) atTop atTop := by
  have ht := Switch.Low.Rate.supercritical hθ hD pref hσ
  simp_rw [robust_fraction] at ht
  constructor
  · exact tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (conjugate_fraction n)
      (by positivity)) ht
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  simp_rw [graphical_fraction (even_two_mul _)]
  exact ht.comp hh

theorem log_rate_of_powers {p : ℕ → ℝ} {a : ℝ} {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hu : ∀ s : ℝ, s < a → Tendsto (fun n => (N n:ℝ)^s * p n) atTop (𝓝 0))
    (hl : ∀ s : ℝ, a < s → Tendsto (fun n => (N n:ℝ)^s * p n) atTop atTop) :
    Tendsto (fun n => -log (p n) / log (N n:ℝ)) atTop (𝓝 a) := by
  have hh : ∀ᶠ n in atTop, 1 < (N n:ℝ) ∧ 0 < p n := by
    filter_upwards [hn.eventually (eventually_gt_atTop 1),
      (hl (a+1) (by linarith)).eventually (eventually_gt_atTop (0:ℝ))] with n h h'
    exact ⟨by exact_mod_cast h,pos_of_mul_pos_right h' (by positivity)⟩
  apply tendsto_order.2
  constructor
  · intro s hs
    filter_upwards [hh,(hu s hs).eventually (gt_mem_nhds zero_lt_one)] with n h h'
    have hp := zero_lt_one.trans h.1
    have hc := log_neg (mul_pos (rpow_pos_of_pos hp _) h.2) h'
    rw [log_mul (rpow_pos_of_pos hp _).ne' h.2.ne',log_rpow hp] at hc
    rw [lt_div_iff₀ (log_pos h.1)]
    linarith
  intro s hs
  filter_upwards [hh,(hl s hs).eventually (eventually_gt_atTop (1:ℝ))] with n h h'
  have hp := zero_lt_one.trans h.1
  have hc := log_pos h'
  rw [log_mul (rpow_pos_of_pos hp _).ne' h.2.ne',log_rpow hp] at hc
  rw [div_lt_iff₀ (log_pos h.1)]
  linarith

theorem stationary_exponent :
    ∃ θ D : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ StationaryPrefactor θ D ∧
      Tendsto (fun n : ℕ => -log (conjugateProbability n).toReal / log (n:ℝ)) atTop (𝓝 (θ/2)) ∧
      Tendsto (fun n : ℕ => -log (graphicalProbability (2*n)).toReal / log (↑(2*n:ℕ):ℝ))
        atTop (𝓝 (θ/2)) := by
  obtain ⟨θ,D,hθ,hb,hD,hp,hu⟩ := stationary_upper
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  refine ⟨θ,D,hθ,hb,hD,hp,?_,?_⟩
  · exact log_rate_of_powers (N:=id) (p:=fun n => (conjugateProbability n).toReal) tendsto_id
      (fun s hs => (hu s hs).1) (fun _ hs => (stationary_lower hθ hD hp hs).1)
  exact log_rate_of_powers (p:=fun n => (graphicalProbability (2*n)).toReal) hh
    (fun s hs => (hu s hs).2.comp hh) (fun _ hs => (stationary_lower hθ hD hp hs).2)

#print axioms stationary_lower
#print axioms stationary_exponent
end KiwiLean.R007
