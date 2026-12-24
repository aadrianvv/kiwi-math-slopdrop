import KiwiLean.R191.ActualVolumeLower

/-!
# R191: simultaneous two-sided variance estimates

The statement below uses a *single* pair of constants and one threshold for
both models and all face indices. The binomial sample size is a natural
number. The Poisson intensity is a nonnegative real, not necessarily
integral. In both models the body K ranges over all compact convex subsets
of Euclidean d-space of volume one.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace KiwiLean.R191

/-- The remaining geometric input to the conjunction argument. -/
def FixedFaceLower (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ K : Set (Ambient d),
    IsCompact K → Convex ℝ K → volume K = 1 → ∀ i : ℕ, i < d →
      c * n * wetVolume K (1/n) ≤
        variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n)

/-- Both sides of R191 (1). The quantifiers before K ensure uniformity. -/
def WetVarianceBounds (d : ℕ) : Prop :=
  ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ c ≤ C ∧ 1 ≤ N ∧
    ∀ K : Set (Ambient d), IsCompact K → Convex ℝ K → volume K = 1 →
      (∀ n : ℕ, N ≤ n →
        (c * (1/n) * wetVolume K (1/n) ≤
          variance (sample (hullVolume volume) n) (iid (volume.restrict K) n) ∧
         variance (sample (hullVolume volume) n) (iid (volume.restrict K) n) ≤
          C * (1/n) * wetVolume K (1/n)) ∧
        ∀ i : ℕ, i < d →
          c * n * wetVolume K (1/n) ≤
            variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n) ∧
          variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n) ≤
            C * n * wetVolume K (1/n)) ∧
      (∀ r : ℝ≥0, (N:ℝ≥0) ≤ r →
        (c * (1/(r:ℝ)) * wetVolume K (1/r) ≤
          variance id (poissonLaw (volume.restrict K) (hullVolume volume) r) ∧
         variance id (poissonLaw (volume.restrict K) (hullVolume volume) r) ≤
          C * (1/(r:ℝ)) * wetVolume K (1/r)) ∧
        ∀ i : ℕ, i < d →
          c * (r:ℝ) * wetVolume K (1/r) ≤
            variance id (poissonLaw (volume.restrict K) (hullFaceCount i) r) ∧
          variance id (poissonLaw (volume.restrict K) (hullFaceCount i) r) ≤
            C * (r:ℝ) * wetVolume K (1/r))

theorem poisson_face_lower_of_fixed {d : ℕ} (hd : 2 ≤ d) (h : FixedFaceLower d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ K : Set (Ambient d),
      IsCompact K → Convex ℝ K → volume K = 1 → ∀ i : ℕ, i < d →
        c * (r:ℝ) * wetVolume K (1/r) ≤
          variance id (poissonLaw (volume.restrict K) (hullFaceCount i) r) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨lowerPoissonFactor d c,lowerPoissonFactor_pos d hc,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ≥0),eventually_ge_atTop (2*(N:ℝ≥0))] with r hr hNr
  intro K hK hcv hvol i hi
  exact poisson_face_lower_of_binomial hd hK hcv hvol (by exact_mod_cast hr)
    (N := N) (by exact_mod_cast hNr) hc (fun n hn => hN n hn K hK hcv hvol i hi)

private theorem widen {c C a A t w v : ℝ} (ha : c ≤ a) (hA : A ≤ C)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hl : a * t * w ≤ v) (hu : v ≤ A * t * w) :
    c * t * w ≤ v ∧ v ≤ C * t * w :=
  ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha ht) hw).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA ht) hw)⟩

/-- The upper estimates, both volume lower estimates, and the Poisson
lower transfer are all internal. Only a fixed-size face lower estimate
is used as an input here. -/
theorem wet_variance_of_binomial_face_lower {d : ℕ} (hd : 2 ≤ d)
    (hface : FixedFaceLower d) : WetVarianceBounds d := by
  obtain ⟨a₁,ha₁,h₁⟩ := binomial_volume_lower d
  obtain ⟨a₂,ha₂,h₂⟩ := hface
  obtain ⟨a₃,ha₃,h₃⟩ := poisson_volume_lower hd
  obtain ⟨a₄,ha₄,h₄⟩ := poisson_face_lower_of_fixed hd ⟨a₂,ha₂,h₂⟩
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp h₁
  obtain ⟨n₂,hn₂⟩ := eventually_atTop.mp h₂
  obtain ⟨r₃,hr₃⟩ := eventually_atTop.mp h₃
  obtain ⟨r₄,hr₄⟩ := eventually_atTop.mp h₄
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (32*(d:ℝ≥0)) (max r₃ r₄))
  let N := 4*d+1+n₁+n₂+n₀
  let c := min (min a₁ a₂) (min a₃ a₄)
  let A₁ := binomialFactor d 1 (wetFactor d) 1
  let A₂ := binomialFactor d 0 (wetFactor d) (2^(d+1))
  let A₃ := poissonFactor d 1 1
  let A₄ := poissonFactor d 0 (2^(d+1))
  let C := max c (max (max A₁ A₂) (max A₃ A₄))
  have hl₁ : c ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hl₂ : c ≤ a₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hl₃ : c ≤ a₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hl₄ : c ≤ a₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hu₁ : A₁ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hu₂ : A₂ ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hu₃ : A₃ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hu₄ : A₄ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨c,C,N,lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),le_max_left _ _,by omega,?_⟩
  intro K hK hc hvol
  constructor
  · intro n hn
    have hu : 4*d+1 ≤ n := by omega
    exact ⟨widen hl₁ hu₁ (by positivity) measureReal_nonneg
      (hn₁ n (by omega) K hK hc hvol) (binomial_volume_upper_auto hd hK hc hvol hu),
      fun i hi => widen hl₂ hu₂ (by positivity) measureReal_nonneg
        (hn₂ n (by omega) K hK hc hvol i hi) (binomial_face_upper_auto hd hK hc hvol hu hi)⟩
  · intro r hr
    have hr' := hn₀.le.trans ((show (n₀:ℝ≥0) ≤ N by exact_mod_cast (show n₀ ≤ N by omega)).trans hr)
    obtain ⟨hrd,h₃',h₄'⟩ := (show 32*(d:ℝ≥0) ≤ r ∧ r₃ ≤ r ∧ r₄ ≤ r by
      simpa only [max_le_iff] using hr')
    have hu : 32*(d:ℝ) ≤ (r:ℝ) := by exact_mod_cast hrd
    exact ⟨widen hl₃ hu₃ (by positivity) measureReal_nonneg
      (hr₃ r h₃' K hK hc hvol) (poisson_volume_upper hd hK hc hvol hu),
      fun i hi => widen hl₄ hu₄ (by positivity) measureReal_nonneg
        (hr₄ r h₄' K hK hc hvol i hi) (poisson_face_upper hd hK hc hvol hu hi)⟩

end KiwiLean.R191
