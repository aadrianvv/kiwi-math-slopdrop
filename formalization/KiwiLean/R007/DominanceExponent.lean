import KiwiLean.R007.MiddlePrice

/-! # Exact logarithmic rates for graphicality and dominance

The exponent for comparison of two independent uniform partitions is
twice the exponent for graphicality. The same rates hold for one fixed
order direction and for domination by the conjugate, respectively.
The common exponent parameter is characterized by the stationary
Gaussian persistence probability in `StationaryPrefactor`.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

namespace Switch.Low.Middle

theorem floor_power {σ : ℝ} (hs : 0 ≤ σ) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, (continuumArea b)^σ *
      exp ((2*σ*((N:ℝ)+3))*Rate.time (pick N n)) ≤ (n:ℝ)^σ := by
  filter_upwards [penultimate_fit N,eventually_gt_atTop (0:ℕ)] with n hf hn
  have he := continuum_area_at_center_pos
  have hl : portion ≤ 1 :=
    (show portion ≤ sideCut/4 from min_le_left ..).trans (by linarith [cut_le_one])
  have hh := hf.trans (mul_le_of_le_one_left (temperature_pos n).le hl)
  rw [penultimate_eq] at hh
  have h : continuumArea b * exp (((N:ℝ)+3)*Rate.time (pick N n))^2 ≤ (n:ℝ) := by
    rw [←temperature_size n hn,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hh _) he.le
  apply le_trans _ (Real.rpow_le_rpow (by positivity) h hs)
  rw [Real.mul_rpow (by positivity) (by positivity),←exp_nat_mul,←exp_mul]
  push_cast
  exact le_of_eq (by ring_nf)

theorem supercritical {θ D σ : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (hσ : θ < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (orderedProbability n).toReal) atTop atTop := by
  obtain ⟨E,he,hE⟩ := exists_between hσ
  have he' := sub_pos.mpr hE
  obtain ⟨N,hN⟩ := exists_nat_gt (penalty/(σ-E))
  have hn : (0:ℝ) < N := (div_pos penalty_pos he').trans hN
  have hp : 0 < 2*σ*((N:ℝ)+3)-2*(E*N+penalty) := by
    linarith [(div_lt_iff₀ he').mp hN]
  obtain ⟨C,hC,hc⟩ := ordered_price hθ hD pref he (N:=N) (by exact_mod_cast hn)
  have hl := Real.tendsto_exp_atTop.comp
    ((Rate.time_large.comp (pick_large N)).const_mul_atTop hp)
  have ha := continuum_area_at_center_pos
  apply tendsto_atTop_mono' _ _
    (hl.const_mul_atTop (by positivity : 0 < (continuumArea b)^σ * C))
  filter_upwards [hc,floor_power (show 0 ≤ σ by linarith) N] with n hh hf
  apply le_trans _ (mul_le_mul hf hh (by positivity) (by positivity))
  simp only [Function.comp_apply]
  rw [sub_mul,sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)

end Switch.Low.Middle

theorem dominance_rate_lower {θ D σ : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (hσ : θ < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (orderedProbability n).toReal) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (comparableProbability n).toReal) atTop atTop := by
  have ht := Switch.Low.Middle.supercritical hθ hD pref hσ
  exact ⟨ht,tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (Switch.ordered_le_comparable n)
    (by positivity)) ht⟩

theorem dominance_exponent :
    ∃ θ D : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ StationaryPrefactor θ D ∧
      Tendsto (fun n : ℕ => -log (conjugateProbability n).toReal / log (n:ℝ)) atTop (𝓝 (θ/2)) ∧
      Tendsto (fun n : ℕ => -log (graphicalProbability (2*n)).toReal / log (↑(2*n:ℕ):ℝ))
        atTop (𝓝 (θ/2)) ∧
      Tendsto (fun n : ℕ => -log (orderedProbability n).toReal / log (n:ℝ)) atTop (𝓝 θ) ∧
      Tendsto (fun n : ℕ => -log (comparableProbability n).toReal / log (n:ℝ)) atTop (𝓝 θ) := by
  obtain ⟨θ,D,hθ,hb,hD,hp,hc,hg,hu⟩ := dominance_rate_upper
  refine ⟨θ,D,hθ,hb,hD,hp,hc,hg,?_,?_⟩
  · exact log_rate_of_powers (N:=id) (p:=fun n => (orderedProbability n).toReal) tendsto_id
      (fun s hs => (hu s hs).1) (fun _ hs => (dominance_rate_lower hθ hD hp hs).1)
  exact log_rate_of_powers (N:=id) (p:=fun n => (comparableProbability n).toReal) tendsto_id
    (fun s hs => (hu s hs).2) (fun _ hs => (dominance_rate_lower hθ hD hp hs).2)

#print axioms dominance_rate_lower
#print axioms dominance_exponent
end KiwiLean.R007
