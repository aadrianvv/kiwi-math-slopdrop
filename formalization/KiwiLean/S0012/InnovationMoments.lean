import KiwiLean.S0012.LevelObservable
import KiwiLean.S0012.LevelSecondMoment
import KiwiLean.S0012.TruncMoments
import KiwiLean.S0012.PopulationMean

/-! True first/second moment controls for the low and high parts of a
GW reproduction increment. The low estimate uses Young's inequality
pointwise rather than a second-moment hypothesis on the original law. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def center (ν : Measure ℕ) (g : ℕ→ℝ) (k : ℕ) : ℝ := g k - ∫ j, g j ∂ν

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0 < m) (hν : offspringMean ν=ENNReal.ofReal m)

include hm hν in
theorem centered_second_expectation (n : ℕ) {g : ℕ→ℝ} (hg : MemLp g 2 ν) :
    Integrable (fun T => (levelObs (center ν g) n T)^2) (gw ν) ∧
    (∫ T, (levelObs (center ν g) n T)^2 ∂gw ν)= m^n * variance g ν := by
  let c := center ν g
  have hc : MemLp c 2 ν := hg.sub (memLp_const _)
  have hz : ∫ k, c k ∂ν = 0 := by
    change (∫ k, g k - ∫ j, g j ∂ν ∂ν)=0
    rw [integral_sub (hg.integrable (by norm_num)) (integrable_const _),integral_const]; simp
  have hL := level_centered_sq ν n hc hz
  change (∫⁻ T, ENNReal.ofReal ((levelObs c n T)^2) ∂gw ν) = _ at hL
  rw [hν,show (∫ k, c k^2 ∂ν) = variance g ν from (variance_eq_integral (measurable_of_countable g).aemeasurable).symm,
    ←ENNReal.ofReal_pow hm.le,←ENNReal.ofReal_mul (pow_nonneg hm.le n)] at hL
  have hI : Integrable (fun T => (levelObs c n T)^2) (gw ν) := ⟨((measurable_levelObs _ _).pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun T=>sq_nonneg _))).mpr (hL ▸ ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun T=>sq_nonneg _))] at hL
  exact ⟨hI,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun T=>sq_nonneg _)) (mul_nonneg (pow_nonneg hm.le _) (variance_nonneg _ _))).mp hL⟩

theorem norm_le_young (x : ℝ) {a : ℝ} (ha : 0<a) : ‖x‖ ≤ (x^2+a^2)/(2*a) := by
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x|-a),sq_abs x]

include hm hν in
theorem low_innovation (n : ℕ) {K t : ℝ} (hK : 0≤K) (ht : 0<t)
    (hI : Integrable (fun k : ℕ => (k:ℝ)) ν) (hM : ∫ k : ℕ, (k:ℝ) ∂ν=m) :
    (∫ T, ‖levelObs (center ν (lowOffspring K)) n T‖ ∂gw ν) ≤ (m^n*K*m+t^2)/(2*t) := by
  let S := levelObs (center ν (lowOffspring K)) n
  obtain ⟨hSq,he⟩ := centered_second_expectation ν hm hν n (low_memLp ν hK)
  have hG : Integrable (fun T => ((S T)^2+t^2)/(2*t)) (gw ν) := (hSq.add (integrable_const _)).div_const _
  have bound (T : Tree) : ‖S T‖≤((S T)^2+t^2)/(2*t) := norm_le_young _ ht
  have hSi : Integrable S (gw ν) := hG.mono' (measurable_levelObs _ _).aestronglyMeasurable (ae_of_all _ bound)
  apply (integral_mono hSi.norm hG bound).trans
  rw [integral_div,integral_add hSq (integrable_const _),integral_const]; simp only [probReal_univ,one_smul]
  rw [he]
  have hV := variance_low_le ν hK hI
  rw [hM] at hV
  have hx : m^n*variance (lowOffspring K) ν ≤ m^n*K*m := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hV (pow_nonneg hm.le n)
  exact div_le_div_of_nonneg_right (add_le_add hx (le_refl (t^2))) (by positivity)

include hm hν in
theorem high_innovation (n : ℕ) {K : ℝ} (hK : 0≤K) (hI : Integrable (fun k : ℕ => (k:ℝ)) ν) :
    (∫ T, ‖levelObs (center ν (highOffspring K)) n T‖ ∂gw ν) ≤ 2*m^n*(∫ k, highOffspring K k ∂ν) := by
  let g := highOffspring K
  let e := ∫ k,g k ∂ν
  have hg (k : ℕ) : 0≤g k := (high_bounds K hK k).1
  have he : 0≤e := integral_nonneg hg
  obtain ⟨hgI,hgE⟩:=levelObs_nn_mean ν hm.le hν n hg (high_integrable ν hK hI)
  obtain ⟨heI,heE⟩:=levelObs_nn_mean ν hm.le hν n (fun _ : ℕ=>he) (integrable_const e)
  have hp (T : Tree) : levelObs (center ν g) n T = levelObs g n T-levelObs (fun _=>e) n T := by simp [center,levelObs,e,Finset.sum_sub_distrib]
  have hb (T : Tree) : ‖levelObs (center ν g) n T‖ ≤ levelObs g n T + levelObs (fun _=>e) n T := by
    rw [hp]
    apply (norm_sub_le _ _).trans_eq
    have h₁ : 0≤levelObs g n T := Finset.sum_nonneg fun _ _ => hg _
    have h₂ : 0≤levelObs (fun _=>e) n T := Finset.sum_nonneg fun _ _ => he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₁,abs_of_nonneg h₂]
  have hSI : Integrable (levelObs (center ν g) n) (gw ν) := (hgI.add heI).mono' (measurable_levelObs _ _).aestronglyMeasurable (ae_of_all _ hb)
  apply (integral_mono hSI.norm (hgI.add heI) hb).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add hgI heI,hgE,heE,integral_const]; simp only [probReal_univ,one_smul,e,g]; ring

#print axioms low_innovation
#print axioms high_innovation
end
end KiwiLean.S0012
