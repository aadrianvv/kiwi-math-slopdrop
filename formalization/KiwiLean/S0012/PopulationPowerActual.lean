import KiwiLean.S0012.PowerSample
import KiwiLean.S0012.PopulationMean
import KiwiLean.S0012.Branching
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! Actual finite-power moment of the normalized Galton-Watson population.
The diagonal coefficient in the iid estimate is exactly one, producing
strict contraction m^{-η} rather than requiring an offspring second moment. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def populationPower (m η : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ T,ENNReal.ofReal ((population m n T)^(1+η)) ∂gw ν

def offspringPower (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν

theorem population_power_step (m η : ℝ) (hm : 0<m) (hν : offspringMean ν=ENNReal.ofReal m)
    (hη : 0<η) (hη' : η≤1) (n : ℕ) (hfinite : populationPower ν m η n≠∞) :
    populationPower ν m η (n+1) ≤
      ENNReal.ofReal ((m^(1+η))⁻¹)*(ENNReal.ofReal m*populationPower ν m η n+
        2*offspringPower ν η) := by
  let g := population m n
  have hg := measurable_population m n
  have hnn := population_nn hm n
  have Hmeas : Measurable (fun T=>g T^(1+η)) := hg.pow_const _
  have Hpow : Integrable (fun T=>g T^(1+η)) (gw ν) :=
    ⟨Hmeas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun T=>Real.rpow_nonneg (hnn T) _)).mpr hfinite⟩
  let F (k : ℕ) (X : ℕ→Tree) := ENNReal.ofReal ((∑ i∈Finset.range k,g (X i))^(1+η))
  have hF (k : ℕ) : Measurable (F k) := ((Finset.measurable_sum _ fun i _=>hg.comp (measurable_pi_apply i)).pow_const _).ennreal_ofReal
  let C := ENNReal.ofReal ((m^(1+η))⁻¹)
  have he (T : Tree) : ENNReal.ofReal ((population m (n+1) T)^(1+η))=C*F (T []) (forest [] T) := by
    rw [population_succ,Real.div_rpow (Finset.sum_nonneg fun i _=>hnn _) hm.le]
    unfold C F g
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (Finset.sum_nonneg fun i _=>hnn _) _),mul_comm]
    rfl
  have hFbound (k : ℕ) : ∫⁻ X,F k X ∂Measure.infinitePi (fun _ : ℕ=>gw ν) ≤
      (k:ℝ≥0∞)*populationPower ν m η n+2*ENNReal.ofReal ((k:ℝ)^(1+η)) := by
    have H := iid_power_budget (gw ν) (Finset.range k) hnn hg (population_integrable ν hm hν n)
      (population_mean_one ν hm hν n) hη hη' Hpow
    have h1 := ofReal_integral_eq_lintegral_ofReal H.1 (ae_of_all _ fun X=>Real.rpow_nonneg (Finset.sum_nonneg fun i _=>hnn _) _)
    have h2 := ofReal_integral_eq_lintegral_ofReal Hpow (ae_of_all _ fun T=>Real.rpow_nonneg (hnn T) _)
    have h3 := ENNReal.ofReal_le_ofReal H.2
    rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun T=>Real.rpow_nonneg (hnn T) _)) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,h2,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] at h3
    simpa [F,populationPower,←h1,Finset.card_range,g] using h3
  have hFS : Measurable (fun T=>F (T []) (forest [] T)) :=
    (measurable_from_prod_countable_right hF).comp ((measurable_pi_apply []).prodMk (measurable_forest []))
  unfold populationPower at ⊢
  simp_rw [he]
  rw [lintegral_const_mul _ hFS,offspring_and_forest ν F hF]
  apply mul_le_mul_left'
  calc
    _ ≤ ∑' k : ℕ,ν {k}*((k:ℝ≥0∞)*populationPower ν m η n+2*ENNReal.ofReal ((k:ℝ)^(1+η))) :=
      ENNReal.tsum_le_tsum fun k=>mul_le_mul_left' (hFbound k) _
    _ = _ := by
      simp_rw [mul_add,←mul_assoc]
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_right]
      have hmean : ∑' k : ℕ,ν {k}*(k:ℝ≥0∞)=ENNReal.ofReal m := by
        rw [←hν,offspringMean,lintegral_countable']; exact tsum_congr fun k=>mul_comm _ _
      rw [hmean]
      congr 1
      simp_rw [show ∀ k : ℕ, ν {k}*2*ENNReal.ofReal ((k:ℝ)^(1+η))=2*(ENNReal.ofReal ((k:ℝ)^(1+η))*ν {k}) from fun _=>by ac_rfl]
      rw [ENNReal.tsum_mul_left,offspringPower,lintegral_countable']

/-- The factor m / m^(1+η) is strictly below one, giving a uniform
finite moment bound for all actual normalized levels. -/
theorem population_power_uniform (m η : ℝ) (hm : 1<m) (hν : offspringMean ν=ENNReal.ofReal m)
    (hη : 0<η) (hη' : η≤1) (hK : offspringPower ν η≠∞) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ,populationPower ν m η n≤ENNReal.ofReal B := by
  let a := (m^(1+η))⁻¹
  let c := a*m
  let D := a*(2*(offspringPower ν η).toReal)
  have mp : 0<m := zero_lt_one.trans hm
  have ap : 0<a := inv_pos.mpr (Real.rpow_pos_of_pos mp _)
  have hcp : 0≤c := mul_nonneg ap.le mp.le
  have hc : c<1 := by
    have H := Real.rpow_lt_rpow_of_exponent_lt hm (by linarith : (1:ℝ)<1+η)
    rw [Real.rpow_one] at H
    dsimp [c,a]
    rw [←div_eq_inv_mul]
    exact (div_lt_one (Real.rpow_pos_of_pos mp _)).mpr H
  let B := max (1:ℝ) (D/(1-c))
  have Bp : 0≤B := zero_le_one.trans (le_max_left _ _)
  have hDB : D≤(1-c)*B := by
    have H := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (D/(1-c))) (sub_nonneg.mpr hc.le)
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hc.ne')] at H
    exact H
  refine ⟨B,Bp,fun n=>?_⟩
  induction n with
  | zero =>
    have H : populationPower ν m η 0=1 := by simp [populationPower]
    rw [H,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  | succ n ih =>
    have hf : populationPower ν m η n≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ih
    have step := population_power_step ν m η mp hν hη hη' n hf
    calc
      _ ≤ ENNReal.ofReal a*(ENNReal.ofReal m*populationPower ν m η n+2*offspringPower ν η) := step
      _ ≤ ENNReal.ofReal a*(ENNReal.ofReal m*ENNReal.ofReal B+2*offspringPower ν η) := by gcongr
      _ = ENNReal.ofReal (c*B+D) := by
        rw [←ENNReal.ofReal_toReal hK,←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
          ←ENNReal.ofReal_mul mp.le,←ENNReal.ofReal_add (mul_nonneg mp.le Bp) (by positivity),←ENNReal.ofReal_mul ap.le]
        unfold c D
        congr 1; ring
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by linarith)

/-- Fatou on the actual martingale population limit, with no assertion of
a finite second moment. -/
theorem popLimit_power_finite (m η : ℝ) (hm : 1<m) (hν : offspringMean ν=ENNReal.ofReal m)
    (hη : 0<η) (hη' : η≤1) (hK : offspringPower ν η≠∞)
    (hlim : ∀ᵐ T ∂gw ν,Tendsto (fun n=>population m n T) atTop (𝓝 (popLimit m T))) :
    (∫⁻ T,ENNReal.ofReal ((popLimit m T)^(1+η)) ∂gw ν)≠∞ := by
  obtain ⟨B,_,hB⟩ := population_power_uniform ν m η hm hν hη hη' hK
  let F (n : ℕ) (T : Tree) := ENNReal.ofReal ((population m n T)^(1+η))
  have hF (n : ℕ) : Measurable (F n) := ((measurable_population _ _).pow_const _).ennreal_ofReal
  have Hlim : ∀ᵐ T ∂gw ν,Tendsto (fun n=>F n T) atTop (𝓝 (ENNReal.ofReal ((popLimit m T)^(1+η)))) := by
    filter_upwards [hlim] with T ht
    exact ENNReal.tendsto_ofReal ((Real.continuous_rpow_const (by linarith : 0≤1+η)).continuousAt.tendsto.comp ht)
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  calc
    _ = ∫⁻ T,liminf (fun n : ℕ=>F n T) atTop ∂gw ν :=
      lintegral_congr_ae (Hlim.mono fun _ h=>h.liminf_eq.symm)
    _ ≤ liminf (fun n=>∫⁻ T,F n T ∂gw ν) atTop := lintegral_liminf_le hF
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (.of_forall hB)

/-- The input may have any positive power moment, not necessarily ≤2. -/
theorem smaller_offspring_power_finite (ε η : ℝ) (hε : 0<ε) (hη : 0<η) (hle : η≤ε)
    (hK : offspringPower ν ε≠∞) : offspringPower ν η≠∞ := by
  apply ne_top_of_le_ne_top hK
  unfold offspringPower
  apply lintegral_mono
  intro k
  apply ENNReal.ofReal_le_ofReal
  by_cases hk : k=0
  · subst k
    simp [Real.zero_rpow (by linarith : 1+η≠0),Real.zero_rpow (by linarith : 1+ε≠0)]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk) (by linarith)

theorem popLimit_some_power_finite (m ε : ℝ) (hm : 1<m) (hν : offspringMean ν=ENNReal.ofReal m)
    (hε : 0<ε) (hK : offspringPower ν ε≠∞)
    (hlim : ∀ᵐ T ∂gw ν,Tendsto (fun n=>population m n T) atTop (𝓝 (popLimit m T))) :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ (∫⁻ T,ENNReal.ofReal ((popLimit m T)^(1+η)) ∂gw ν)≠∞ := by
  let η := min ε 1
  have hp : 0<η := lt_min hε zero_lt_one
  have h1 : η≤1 := min_le_right _ _
  have hf := smaller_offspring_power_finite ν ε η hε hp (min_le_left _ _) hK
  exact ⟨η,hp,h1,popLimit_power_finite ν m η hm hν hp h1 hf hlim⟩

#print axioms population_power_step
#print axioms population_power_uniform
#print axioms popLimit_power_finite
#print axioms popLimit_some_power_finite
end
end KiwiLean.S0012
