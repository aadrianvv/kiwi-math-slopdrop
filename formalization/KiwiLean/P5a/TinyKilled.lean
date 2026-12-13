import KiwiLean.P5a.TinyFree
import KiwiLean.P5a.DualOneHit

/-! A diffusive band of one-hit lower bounds for the killed forward
operator. This estimates the isolated local operator, not the conditional
law at a launch slot of a selected skeleton crossing. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory Filter Set KiwiLean.P5a.Tiny
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

def band (ε R : ℝ) : ℕ := ⌊ε^2 * R^2⌋₊

theorem band_tendsto {ε : ℝ} (hε : 0 < ε) : Tendsto (band ε) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (pow_pos hε 2))

private theorem select_band {c C W : ℝ} (hc : 0 < c) (hC : 0 < C) (hW : 0 ≤ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, ∀ n : ℕ, n ≤ band ε R + band ε R →
      4*C*(n*W) ≤ c*(R/5)^2 := by
  let ε := √(c/(200*C*(W+1)))
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε^2 * (200*C*(W+1)) = c := by
    unfold ε
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨ε,hε,fun R n hn => ?_⟩
  have hb : (band ε R:ℝ) ≤ ε^2 * R^2 := Nat.floor_le (by positivity)
  have hn' : (n:ℝ) ≤ 2*(ε^2 * R^2) := by
    have H : (n:ℝ) ≤ (band ε R:ℝ) + band ε R := by exact_mod_cast hn
    linarith
  calc
    _ ≤ 4*C*(2*(ε^2*R^2)*(W+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hn' (by linarith) hW (by positivity)) (by positivity)
    _ = ε^2 * (200*C*(W+1)) * (R/5)^2 := by ring
    _ = _ := by rw [he]

/-- For every positive integer time, a global upper estimate, and
for all sufficiently large crossing radii, a lower estimate simultaneously
at every even time 2n with n ∈ [N,2N], N = floor(ε² R²). -/
def KilledWindows (π : Measure Proposal) (A ε c C : ℝ) : Prop :=
  (∀ R : ℝ, ∀ n : ℕ, 0 < n → ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, Test f →
    (∀ x, x ∉ Icc a b → f x = 0) → ∀ z, land π R n f z ≤ C * ((b-a)/√n)) ∧
  ∀ᶠ R in atTop, 0 < band ε R ∧
    ∀ n : ℕ, band ε R ≤ n → n ≤ band ε R + band ε R →
    ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, Test f → (∀ x, x ∉ Icc a b → f x = 0) →
      (∀ x, x ∈ Ioo a b → f x = 1) → ∀ z : ℝ, |z| ≤ 2 * (R/5) →
      z-A*√(band ε R) ≤ a → b ≤ z+A*√(band ε R) →
      c * ((b-a)/√(band ε R)) ≤ land π R (n+n) f z

theorem local_to_killed {μ : Measure ℝ} {π : Measure Proposal} {A c C W : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hW : 0 ≤ W)
    (hu : FreeWindowBounds μ A c C) (hk : LocalBounds μ π W) :
    ∃ ε : ℝ, 0 < ε ∧ KilledWindows π A ε (c/4) C := by
  obtain ⟨ε,hε,hsmall⟩ := select_band hc hC hW
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu.2
  refine ⟨ε,hε,?_,?_⟩
  · intro R n hn a b hab f hf ho z
    exact (hk.1 R n f hf z).trans (hu.1 n hn a b hab f hf ho z)
  · filter_upwards [eventually_gt_atTop 0,(band_tendsto hε).eventually (eventually_gt_atTop 0),
      (band_tendsto hε).eventually (eventually_ge_atTop N)] with R hR hp hRN
    refine ⟨hp,?_⟩
    intro n hn hn' a b hab f hf ho hi z hz ha hb
    have hn0 := hp.trans_le hn
    have hs : (√(band ε R):ℝ) ≤ √n :=
      Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hs' : (√n:ℝ) ≤ 2 * √(band ε R) :=
      (Real.sqrt_le_sqrt (by exact_mod_cast hn')).trans (two_sqrt hp).2
    have hAs := mul_le_mul_of_nonneg_left hs hA.le
    have hlow := hN n (hRN.trans hn) a b hab f hf hi z (by linarith) (by linarith)
    have ht : 0 ≤ (b-a)/√n := div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
    have h := hk.2 R (R/5) (by positivity) (by linarith) n f hf z hz C c _ ht
      (hu.1 n hn0 a b hab f hf ho) hlow (hsmall R n hn')
    refine le_trans ?_ h
    calc
      _ = c * ((b-a)/(2*√(band ε R))) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (div_le_div₀ (sub_nonneg.mpr hab.le) le_rfl (by positivity) hs') hc.le)
        (by norm_num)

/-- A single proposal law works at all sufficiently large radii and
arbitrarily small bin widths. -/
theorem killed_windows {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
    (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hm : Moments μ) (hv : 0 < ∫ x, x^2 ∂μ) {A : ℝ} (hA : 0 < A) :
    ∃ (π : Measure Proposal) (ε c C : ℝ), IsProbabilityMeasure π ∧
      (∀ᵐ p ∂π, live p) ∧ singleLaw π = μ ∧ 0 < ε ∧ 0 < c ∧ 0 < C ∧
      KilledWindows π A ε c C ∧ FreeWindowBounds μ A (4*c) C := by
  have hac := Measure.absolutelyContinuous_of_le_smul hμ
  have hz : ∀ᵐ x ∂μ, x ≠ 0 := by
    exact measure_eq_zero_iff_ae_notMem.mp (hac (measure_singleton (0:ℝ)))
  obtain ⟨π,W,hπ,hp,he,hW,hk⟩ := one_hit_coupling hm hz
  obtain ⟨c,C,hc,hC,hu⟩ := free_windows hμ hD hm.mean hv hA
  obtain ⟨ε,hε,h⟩ := local_to_killed hA hc hC hW hu hk
  refine ⟨π,ε,c/4,C,hπ,hp,he,hε,by positivity,hC,h,?_⟩
  rw [show 4*(c/4) = c by ring]
  exact hu

#print axioms killed_windows
end
end KiwiLean.P5a.Crossing.Dual.Local