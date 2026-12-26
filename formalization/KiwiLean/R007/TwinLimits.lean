import KiwiLean.R007.TwinCosts

/-! # Squaring the low price at half the desired exponent -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Gaussian
open scoped ENNReal NNReal Classical Topology

theorem dyadic_limit {N : ℕ} {σ : ℝ} (hs : 0 ≤ σ) {V : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ V n) {U : ℕ → ℝ} (hu : Negligible (2*σ*((N:ℝ)+2)) U)
    (h : ∀ᶠ n in atTop, V n ≤ U (chosen N n)) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * V n) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := power_cover N hs
  unfold Negligible at hu
  have ht := ((hu.comp (chosen_large N)).abs).const_mul K
  simp only [abs_zero,mul_zero,Function.comp_apply] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    exact mul_nonneg (by positivity) (hv n)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [abs_mul,abs_of_pos (exp_pos _),← mul_assoc K]
  exact mul_le_mul (hk n hn') (hn.trans (le_abs_self _)) (hv n) (by positivity)

theorem slope_limit (N : ℕ) {σ : ℝ} (hs : 0 ≤ σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * slopeFail (chosen N n)) atTop (𝓝 0) := by
  exact dyadic_limit (U:=slopeFail) (N:=N) hs (fun _ => (exp_pos _).le)
    (double_exp _ (by norm_num : (0:ℝ) < 1/16)) (Eventually.of_forall (fun _ => le_rfl))

theorem end_limit (N : ℕ) {σ : ℝ} (hs : 0 ≤ σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * endFail n N (chosen N n)) atTop (𝓝 0) := by
  let D := 2*σ*((N:ℝ)+2)
  obtain ⟨l,hl⟩ := exists_nat_gt (D*384)
  let k := 2*(l+1)
  have hk : D < (k:ℝ)/384 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 384)).mpr (hl.trans_le (by exact_mod_cast
      (show l ≤ k by unfold k; omega)))
  apply dyadic_limit hs (fun _ => measureReal_nonneg)
    (N:=N) (plain hk (2*prefixMomentConstant k))
  filter_upwards with n
  apply (atypical_price (temperature_pos n) (by positivity) (exp_pos _)
    (show 2 ≤ k by unfold k; omega) (even_two_mul _)).trans_eq
  rw [←exp_nat_mul,show (k:ℝ)/384*time (chosen N n) =
    k*(time (chosen N n)/384) by ring,exp_neg]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem low_limit (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {B E σ : ℝ} {N : ℕ} (hN : 0 < N) (hs : 0 ≤ σ) (hD : 2*σ*((N:ℝ)+2) < E*N)
    (price : ∀ᶠ T : ℝ in atTop, ∀ a δ : ℝ, 0 ≤ a → δ ≤ envelope (a+T) →
          P.real (softInterval J a T δ) ≤ B*exp (-(E*T))) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * lowTest n N (chosen N n)) atTop (𝓝 0) := by
  let D := 2*σ*((N:ℝ)+2)
  obtain ⟨U,hu,hprice⟩ := priced law hN hD price
  obtain ⟨l,hl⟩ := exists_nat_gt (D*384)
  let p := 2*(l+48)
  have hp : D < (p:ℝ)/384 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 384)).mpr (hl.trans_le (by exact_mod_cast
      (show l ≤ p by unfold p; omega)))
  apply dyadic_limit hs (fun _ => measureReal_nonneg) (N:=N) (hu.add (coupling_loss hp N))
  filter_upwards [(chosen_large N).eventually hprice,fit N] with n hn hf
  let j := chosen N n
  have hm := temperature_pos n
  have hh := hf.trans (available_le n)
  obtain ⟨A⟩ := initial_windows hm _ hh (show 96 ≤ p by unfold p; omega)
    (even_two_mul _) (exp_pos (time j / 384))
  apply (A.transfer (by positivity) (by positivity : 0 < 2^j) _).trans
  exact add_le_add (hn _ hm hh) le_rfl

theorem square_limit {V : ℕ → ℝ} {σ : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(σ/2) * V n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * V n^2) atTop (𝓝 0) := by
  have hh := h.mul h
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mul_mul_mul_comm,←Real.rpow_add (by positivity),add_halves,sq]

#print axioms low_limit
#print axioms end_limit
end KiwiLean.R007.Switch.Low.Rate
