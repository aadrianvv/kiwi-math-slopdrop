import KiwiLean.R007.TwinLimits

/-! # The subcritical dominance exponent equals twice the single upper exponent -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology

namespace Switch.Low.Rate

theorem ordered_limit {N : ℕ} {σ : ℝ} (hs : 0 ≤ σ)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(σ/2) * lowTest n N (chosen N n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (orderedProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨B,C,hb,hc,hu⟩ := twin_bound
  have ht := short_loss σ
  have hl := ((((square_limit h).add ht).const_mul B).add ht).const_mul B
  have hr := (((ht.div_const reservePrice).add (((end_limit N hs).add ht).const_mul B)).add
    ((slope_limit N hs).const_mul C)).const_mul 2
  have hj := hl.add hr
  simp only [zero_div,mul_zero,zero_add] at hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hj
  · filter_upwards with n
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  filter_upwards [hu N] with n hn
  apply (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (n:ℝ)^σ)).trans_eq
  ring

theorem both {θ D : ℝ} (hθ : 0 < θ) (pref : StationaryPrefactor θ D)
    {σ : ℝ} (hs : σ < θ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (orderedProbability n).toReal) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (comparableProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨Ω,m,P,p,J,law⟩ := exists_family Driving
  obtain ⟨θ',D',_,hd,hg,hh⟩ := shifted_prefactor law
  simp_rw [same_free law] at hg
  have he : θ = θ' := tendsto_nhds_unique (pref law).2 (log_rate_of_positive_prefactor hd hg)
  subst θ'
  let τ := max σ 0
  have ht : τ/2 < θ/2 := div_lt_div_of_pos_right (max_lt hs hθ) (by norm_num)
  have hp := le_max_right σ 0
  obtain ⟨r,N,hr,hN,hD⟩ := choose_window hθ (show 0 ≤ τ/2 by unfold τ; positivity) ht
  obtain ⟨B,_,hprice⟩ := hh r hr
  have hu := ordered_limit hp (N:=N) (low_limit law hN (show 0 ≤ τ/2 by unfold τ; positivity) hD hprice)
  have hf : Tendsto (fun n : ℕ => (n:ℝ)^σ * (orderedProbability n).toReal) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards with n
      exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left _ _))
      ENNReal.toReal_nonneg
  refine ⟨hf,?_⟩
  have hu' := hf.const_mul 2
  rw [mul_zero] at hu'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
  · filter_upwards with n
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  filter_upwards with n
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (comparable_le_twice n) (by positivity)

end Switch.Low.Rate

theorem dominance_rate_upper :
    ∃ θ D : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ StationaryPrefactor θ D ∧
      Tendsto (fun n : ℕ => -log (conjugateProbability n).toReal / log (n:ℝ)) atTop (𝓝 (θ/2)) ∧
      Tendsto (fun n : ℕ => -log (graphicalProbability (2*n)).toReal / log (↑(2*n:ℕ):ℝ))
        atTop (𝓝 (θ/2)) ∧
      ∀ σ : ℝ, σ < θ →
        Tendsto (fun n : ℕ => (n:ℝ)^σ * (orderedProbability n).toReal) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^σ * (comparableProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨θ,D,hθ,hb,hD,hp,hc,hg⟩ := stationary_exponent
  exact ⟨θ,D,hθ,hb,hD,hp,hc,hg,fun _ hs => Switch.Low.Rate.both hθ hp hs⟩

#print axioms dominance_rate_upper
end KiwiLean.R007
