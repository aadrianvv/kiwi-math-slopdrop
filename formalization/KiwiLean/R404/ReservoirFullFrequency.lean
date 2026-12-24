import KiwiLean.R404.ReservoirMassLimit
import KiwiLean.R404.ReservoirArcBounds

/-! A quadratic characteristic gap on the full fundamental interval suffices
for domination after standardization. The interval grows to the real line. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

omit [∀ k i, IsProbabilityMeasure (ν k i)] in
theorem norm_standardizedKernel_le_gaussian
    (c : ∀ k, ι k → ℝ) (s : ℕ → ℝ) (k : ℕ) {a B : ℝ} (ha : 0 ≤ a)
    (hB : 0 < B) (hs : 0 < s k) (hsize : (s k)^2 ≤ B * (Fintype.card (ι k):ℝ))
    (hGap : ∀ i θ, |θ| ≤ Real.pi →
      ‖centeredPhaseMean (ν k i) θ (c k i)‖ ≤ 1 - a * θ^2)
    {u : ℝ} (hu : u ∈ fullFrequency s k) :
    ‖standardizedKernel ν c s k u‖ ≤ Real.exp (-(a/B)*u^2) := by
  have hp : |u/s k| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    exact ⟨by linarith only [hu.1], hu.2⟩
  refine (norm_product_of_quadratic_gap Finset.univ
    (fun i => centeredPhaseMean (ν k i) (u/s k) (c k i))
    (fun i _ => hGap i _ hp)).trans ?_
  rw [card_univ, Real.exp_le_exp]
  have hr : -(a * u^2) ≤ 0 := neg_nonpos.mpr (mul_nonneg ha (sq_nonneg _))
  apply (mul_le_mul_iff_right₀ (show 0 < B * (s k)^2 by positivity)).mp
  calc
    _ = -(a * u^2) * (B * (Fintype.card (ι k):ℝ)) := by
      field_simp [hs.ne']
    _ ≤ -(a * u^2) * (s k)^2 := mul_le_mul_of_nonpos_left hsize hr
    _ = _ := by field_simp [hB.ne']

theorem reservoir_scaled_mass_from_quadratic_gap
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (s : ℕ → ℝ) {a B : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hs : ∀ k, 0 < s k) (hdiv : Tendsto s atTop atTop)
    (hsize : ∀ k, (s k)^2 ≤ B * (Fintype.card (ι k):ℝ))
    (hGap : ∀ k i θ, |θ| ≤ Real.pi →
      ‖centeredPhaseMean (ν k i) θ (c k i)‖ ≤ 1 - a * θ^2)
    (hmean : ∀ k, ∑ i,c k i = (n k:ℝ))
    (hint : ∀ k, IntegrableOn (standardizedKernel ν c s k) (fullFrequency s k))
    (hLocal : ∀ z, Tendsto (fun k => standardizedKernel ν c s k z)
      atTop (𝓝 (Real.exp (-(z^2/2)):ℂ))) :
    Tendsto (fun k => s k * reservoirProductMass (ν k) (n k)) atTop
      (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi))) := by
  let r (k : ℕ) := Real.pi*s k
  have hset (k : ℕ) : mainFrequency r k = fullFrequency s k := by
    simp only [mainFrequency, fullFrequency, r, neg_mul]
  have hMain : Tendsto (fun k => ∫ u, mainArcReal ν c s r k u) atTop
      (𝓝 (Real.sqrt (2*Real.pi))) := by
    apply reservoir_gaussian_main_arc _ (div_pos ha hB)
    · intro k
      unfold mainArcReal
      rw [hset k]
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr (hint k).re).aestronglyMeasurable
    · intro k u
      unfold mainArcReal
      rw [hset k]
      by_cases hu : u ∈ fullFrequency s k
      · rw [indicator_of_mem hu]
        exact ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans
          (norm_standardizedKernel_le_gaussian ν c s k ha.le hB (hs k) (hsize k)
            (hGap k) hu)
      · rw [indicator_of_notMem hu,norm_zero]
        exact (Real.exp_pos _).le
    · intro z
      have hR : ∀ᶠ k in atTop, |z|+1 ≤ Real.pi * s k := by
        filter_upwards [hdiv.eventually_ge_atTop ((|z|+1)/Real.pi)] with k hk
        exact (div_le_iff₀ Real.pi_pos).mp hk |>.trans_eq (mul_comm _ _)
      have hEq : (fun k => (standardizedKernel ν c s k z).re) =ᶠ[atTop]
          (fun k => mainArcReal ν c s r k z) := by
        filter_upwards [hR] with k hk
        have hl := le_abs_self z
        have hr := neg_abs_le z
        have hz : z ∈ fullFrequency s k := by
          exact ⟨by linarith, by linarith⟩
        simp only [mainArcReal,hset,indicator_of_mem hz]
      have h := (Complex.continuous_re.tendsto (Real.exp (-(z^2/2)):ℂ)).comp (hLocal z)
      convert h.congr' hEq using 1
      simp only [Complex.ofReal_re]
      congr 2
      ring
  have hFar : Tendsto (fun k => ∫ u, farArcReal ν c s r k u) atTop (𝓝 0) := by
    simpa only [farArcReal,hset,sdiff_self,indicator_empty,Pi.zero_apply,integral_zero]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  exact reservoir_scaled_mass_tendsto ν c n s r hmean hs (fun _ => le_rfl) hint hMain hFar

#print axioms norm_standardizedKernel_le_gaussian
#print axioms reservoir_scaled_mass_from_quadratic_gap

end KiwiLean.R404
