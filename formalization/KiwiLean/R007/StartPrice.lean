import KiwiLean.R007.StartScale

/-! # The uniform graphical fraction at the prescribed log cost -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

theorem graphical_price {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (he : θ < E) {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * exp (-((E*N+13/4)*time (chosen (N+1) n))) ≤ fraction n (gapTests id) := by
  have ha := amp_pos
  have ho := outer_pos N
  refine ⟨1/(409600*(512*amp*√(outerCost N))),by positivity,?_⟩
  have hl := chosen_large (N+1)
  filter_upwards [reserve_transfer,fit (N+1),temperature_large.eventually_ge_atTop 1,
    hl.eventually (start_lower hθ hD pref he hN),hl.eventually (charge_room N),
    hl.eventually (buffer_room N)] with n ht hf hm hj hr hx
  let j := chosen (N+1) n
  let m := 2^span N j
  let R := exp (time j / 4)
  let x := buffer (temperature n) N j / 2
  have hs := (span_grow N j).trans hf
  have hm' : (m:ℝ) ≤ available n := by unfold m; exact_mod_cast hs
  have hs' := hs.trans (available_le n)
  obtain ⟨hu,hp⟩ := hj n hs'
  obtain ⟨h1,h2,h3⟩ := hx n hm hs'
  have hr' : R*√(m:ℝ) ≤ tol * √(temperature n) := by
    unfold m R
    push_cast
    exact hr (hf.trans (available_le n))
  have hb : 0 < m := by unfold m; positivity
  apply le_trans _ (ht hb hm' (exp_pos _) hr' hu h1 h2 h3)
  apply le_trans _ (mul_le_mul hp (buffer_price N n) (by positivity) (start_nonneg _ _ _ _))
  rw [show -((E*N+13/4)*time (chosen (N+1) n)) =
    -((E*N+2)*time (chosen (N+1) n)) + -(5/4*time (chosen (N+1) n)) by ring,exp_add]
  exact le_of_eq (by ring)

theorem power_floor {σ : ℝ} (hs : 0 ≤ σ) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, (continuumArea b)^σ *
      exp ((2*σ*((N:ℝ)+3))*time (chosen (N+1) n)) ≤ (n:ℝ)^σ := by
  filter_upwards [fit (N+1),eventually_gt_atTop (0:ℕ)] with n hf hn
  have he := continuum_area_at_center_pos
  have hh := hf.trans (available_le n)
  rw [span_eq,Nat.cast_succ,show (N:ℝ)+1+2 = N+3 by ring] at hh
  have h : continuumArea b * exp (((N:ℝ)+3)*time (chosen (N+1) n))^2 ≤ (n:ℝ) := by
    rw [←temperature_size n hn,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hh _) he.le
  apply le_trans _ (Real.rpow_le_rpow (by positivity) h hs)
  rw [Real.mul_rpow (by positivity) (by positivity),←exp_nat_mul,←exp_mul]
  push_cast
  exact le_of_eq (by ring_nf)

theorem supercritical {θ D σ : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (hσ : θ/2 < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * fraction n (gapTests id)) atTop atTop := by
  obtain ⟨E,he,hE⟩ := exists_between (show θ < 2*σ by linarith)
  have he' : 0 < 2*σ-E := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4/(2*σ-E))
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hp : 0 < 2*σ*((N:ℝ)+3)-(E*N+13/4) := by
    linarith [(div_lt_iff₀ he').mp hN]
  obtain ⟨C,hC,hc⟩ := graphical_price hθ hD pref he (N:=N) (by exact_mod_cast hn)
  have hl := Real.tendsto_exp_atTop.comp
    ((time_large.comp (chosen_large (N+1))).const_mul_atTop hp)
  have ha := continuum_area_at_center_pos
  apply tendsto_atTop_mono' _ _
    (hl.const_mul_atTop (by positivity : 0 < (continuumArea b)^σ * C))
  filter_upwards [hc,power_floor (show 0 ≤ σ by linarith) N] with n hh hf
  apply le_trans _ (mul_le_mul hf hh (by positivity) (by positivity))
  simp only [Function.comp_apply]
  rw [sub_mul,sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)

#print axioms supercritical
end KiwiLean.R007.Switch.Low.Rate
