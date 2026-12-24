import KiwiLean.P5d.SmoothQuiet
import KiwiLean.P5d.SmoothGrowth

/-! Remove the smoothing from directional prices, on opposite
sides of a positive or negative gap test. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Filter KiwiLean.P5d.Haar
noncomputable section

section
variable {X : Type} [MeasurableSpace X] {M : ℝ} {f g : X → ℝ} {A : Set X}

private theorem off (P : ProbabilityMeasure X) (hf : Test M f) (hg : Test M g)
    (ha : MeasurableSet A) (he : (P : Measure X).real A * M ≤ 1) (h : ∀ x ∉ A, f x ≤ g x) :
    avg P f ≤ avg P g + 1 := by
  let μ := (P : Measure X)
  have hi : Integrable (A.indicator (fun _ ↦ M)) μ := (integrable_const _).indicator ha
  have hh : f ≤ g + A.indicator (fun _ ↦ M) := by
    intro x
    rw [Pi.add_apply]
    by_cases hw : x ∈ A
    · rw [Set.indicator_of_mem hw]
      exact (hf.bound x).trans (le_add_of_nonneg_left (hg.nonneg x))
    · rw [Set.indicator_of_notMem hw,add_zero]
      exact h x hw
  have hb := integral_mono (hf.int μ) ((hg.int μ).add hi) hh
  change (∫ x, f x ∂μ) ≤ ∫ x, g x + A.indicator (fun _ ↦ M) x ∂μ at hb
  rw [integral_add (hg.int μ) hi,integral_indicator_const _ ha,smul_eq_mul] at hb
  exact hb.trans (add_le_add le_rfl he)

private theorem add_unit (P : ProbabilityMeasure X) (hf : Test M f) (hg : Test M g)
    (h : ∀ x, f x ≤ g x + 1) : avg P f ≤ avg P g + 1 := by
  let μ := (P : Measure X)
  have hh := integral_mono (hf.int μ) ((hg.int μ).add (integrable_const (1:ℝ))) h
  change (∫ x, f x ∂μ) ≤ ∫ x, g x + 1 ∂μ at hh
  rw [integral_add (hg.int μ) (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  exact hh

private theorem fixed (hf : Test M f) (x : X) : Test M (fun _ : X ↦ f x) :=
  ⟨measurable_const,fun _ ↦ hf.nonneg x,fun _ ↦ hf.bound x⟩

private theorem avg_fixed (P : ProbabilityMeasure X) (b : ℝ) : avg P (fun _ ↦ b) = b := by
  unfold avg
  rw [integral_const,probReal_univ,one_smul]

end

variable {d k : ℕ} {P G : ProbabilityMeasure (VectorD d)}
    {F H : ℕ → (ℕ → VectorD d) → ℕ} {g : ℝ}

def direct (P : ProbabilityMeasure (VectorD d)) (k : ℕ) (F : ℕ → (ℕ → VectorD d) → ℕ) :=
  avg (rowLaw P k) (value F)

theorem direct_one (P : ProbabilityMeasure (VectorD d)) (hf : WordScore F)
    (h : ∀ x, 0 < F (2^k) x) : 1 ≤ direct P k F :=
  hf.mean_pos (μ := (rowLaw P k : Measure (Coeff k d))) (extendWord_measurable _) h

theorem bracket (P : ProbabilityMeasure (VectorD d))
    (he : (rowLaw G k : Measure (Coeff k d)).real (loud d k) * (2:ℝ)^k ≤ 1)
    (hf : WordScore F) (hh : WordScore H)
    (h : ∀ z ∉ loud d k, ∀ x, value F x ≤ gain g (noisy x z) ∧ gain g (noisy x z) ≤ value H x) :
    direct P k F ≤ smoothed P G k g + 1 ∧ smoothed P G k g ≤ direct P k H + 1 := by
  have ht := (gain_priced (m := k) (d := d) g).toTest
  have hs := (ht.blur G k).comp (raw_measurable d k)
  have hu (x : Coeff k d) : Test ((2:ℝ)^k) (fun z ↦ gain g (noisy x z)) :=
    ht.comp (measurable_const.add (measurable_id.const_smul ((k:ℝ)^20)))
  constructor
  · apply add_unit _ (value_test hf k) hs
    intro x
    have hw := off (rowLaw G k) (fixed (value_test hf k) x) (hu x)
      (loud_measurable d k) he (fun z hz ↦ (h z hz x).1)
    rw [avg_fixed] at hw
    exact hw
  · apply add_unit _ hs (value_test hh k)
    intro x
    have hw := off (rowLaw G k) (hu x) (fixed (value_test hh k) x)
      (loud_measurable d k) he (fun z hz ↦ (h z hz x).2)
    rw [avg_fixed] at hw
    exact hw

theorem priced_direct (hc : ∀ᶠ k : ℕ in atTop, Smooth.LocalPrice P G k)
    (hg : CenteredLaw (G : Measure (VectorD d))) :
    ∀ᶠ k : ℕ in atTop,
      direct G k (gapScore (168*(k:ℝ)^24)) ≤ 16*direct P k strictLis ∧
      direct P k weakLis ≤ 16*direct G k (gapScore (-(72*(k:ℝ)^24))) := by
  filter_upwards [priced_smoothed hc hg,loud_small hg,eventually_gt_atTop 0] with k hm he hk
  have hN : 0 < 2^k := by positivity
  have hu (A : ProbabilityMeasure (VectorD d)) :=
    bracket A he (gap_wordScore (168*(k:ℝ)^24) d) (strict_wordScore d)
      (g := 84*(k:ℝ)^24) (fun z hz x ↦ (quiet_scores hk hz x).1)
  have hv (A : ProbabilityMeasure (VectorD d)) :=
    bracket A he (weak_wordScore d) (gap_wordScore (-(72*(k:ℝ)^24)) d)
      (g := -(36*(k:ℝ)^24)) (fun z hz x ↦ (quiet_scores hk hz x).2)
  constructor
  · have hh := direct_one P (k := k) (strict_wordScore d) (strict_pos hN)
    linarith only [(hu G).1,(hm (84*(k:ℝ)^24)).2,(hu P).2,hh]
  · have hh := direct_one G (k := k) (gap_wordScore (-(72*(k:ℝ)^24)) d) (gap_pos _ hN)
    linarith only [(hv P).1,(hm (-(36*(k:ℝ)^24))).1,(hv G).2,hh]

#print axioms priced_direct
end
end KiwiLean.P5d.Hybrid
