import KiwiLean.R404.TriangularOutsideBounded
import KiwiLean.R404.TriangularCompactProfiles
import KiwiLean.R404.WeightedWindow

/-! R404 §6: recover weighted uniform convergence for the actual
cardinality probabilities, and transfer polynomial tail bounds to
every limiting derivative profile. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff CompactlySupported

namespace KiwiLean.R404.Triangular

def CardinalityWindowLimit (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ j (I : Set ℝ), IsCompact I → ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1, cardinalityParameter n p ∈ I →
      |scaledCardinalityDiff j n p - F j (cardinalityParameter n p)| < ε

def CardinalityOutsideDecay : Prop :=
  ∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ (n : ℕ), 2 ≤ n → ∀ p : Set.Icc (0:ℝ) 1,
    1 ≤ |cardinalityParameter n p| →
      |scaledCardinalityDiff j n p| ≤ B * (1+|cardinalityParameter n p|)^(-H)

def admissibleCardinalityParameters (n : ℕ) : Set ℝ :=
  {x | 2 ≤ n ∧ ∃ p : Set.Icc (0:ℝ) 1, cardinalityParameter n p = x}

theorem eventually_admissibleCardinalityParameters (x : ℝ) :
    ∀ᶠ n in atTop, x ∈ admissibleCardinalityParameters n := by
  have E := tendsto_cardinalityScale.eventually (constantNearCriticalPath x).parameter_eq
  filter_upwards [E,eventually_ge_atTop (2:ℕ)] with n e hn
  let p := nearCriticalProbability x (cardinalityScale n)
  change (p:ℝ) = 1/2+x*(cardinalityScale n)^(-(3/4:ℝ)) at e
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (cardinalityScale n)^(-(3/4:ℝ)) = ((n:ℝ)^parameterExponent)⁻¹ := by
    rw [cardinalityScale,← Real.rpow_mul hn'.le,
      show (1/volumeExponent)*(-(3/4:ℝ)) = -parameterExponent by norm_num [volumeExponent,parameterExponent],
      Real.rpow_neg hn'.le]
  refine ⟨hn,p,?_⟩
  rw [cardinalityParameter,e,add_sub_cancel_left,he,mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hn' _).ne',mul_one]

def parameterCardinalityObservation (j n : ℕ) (x : ℝ) : ℝ :=
  nearCriticalWindowObservation j (cardinalityScale n) (x,⟨1,by norm_num⟩)

theorem parameterCardinalityObservation_eq (j n : ℕ) (hn : 2 ≤ n) (p : Set.Icc (0:ℝ) 1) :
    parameterCardinalityObservation j n (cardinalityParameter n p) = scaledCardinalityDiff j n p :=
  nearCritical_cardinalityScale_observation j n (by omega) p

theorem weightedCardinality_of_finite_decay {F : ℕ → ℝ → ℝ}
    (hWindow : CardinalityWindowLimit F) (hTail : CardinalityOutsideDecay) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1,
      (1+|cardinalityParameter n p|)^H *
        |scaledCardinalityDiff j n p - F j (cardinalityParameter n p)| ≤ ε := by
  obtain ⟨C,hC,tail⟩ := hTail j (H+1) (by linarith)
  have acc (x : ℝ) : ∃ N : ℕ, ∀ n ≥ N, x ∈ admissibleCardinalityParameters n :=
    eventually_atTop.mp (eventually_admissibleCardinalityParameters x)
  have win (R e : ℝ) (he : 0 < e) : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissibleCardinalityParameters n,
      |x| ≤ R → |parameterCardinalityObservation j n x - F j x| ≤ e := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hWindow j (Icc (-R) R) isCompact_Icc e he)
    refine ⟨N,?_⟩
    intro n hn x hx hR
    obtain ⟨hn2,p,rfl⟩ := hx
    rw [parameterCardinalityObservation_eq j n hn2 p]
    exact (hN n hn p (abs_le.mp hR)).le
  have tail' (n : ℕ) (x : ℝ) (hx : x ∈ admissibleCardinalityParameters n) (hx1 : 1 ≤ |x|) :
      |parameterCardinalityObservation j n x| ≤ C * (1+|x|)^(-(H+1)) := by
    obtain ⟨hn,p,rfl⟩ := hx
    rw [parameterCardinalityObservation_eq j n hn p]
    exact tail n hn p hx1
  obtain ⟨N,hN⟩ := weighted_window_of_finite_decay H C hH hC admissibleCardinalityParameters
    (parameterCardinalityObservation j) (F j) acc win tail' ε hε
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with n hn hn2 p
  simpa only [parameterCardinalityObservation_eq j n hn2 p] using
    hN n hn (cardinalityParameter n p) ⟨hn2,p,rfl⟩

theorem limitingCardinalityProfile_rapidDecay {F : ℕ → ℝ → ℝ}
    (hF : ∀ j, Continuous (F j)) (hWindow : CardinalityWindowLimit F)
    (hTail : CardinalityOutsideDecay) (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H) := by
  obtain ⟨C,hC,tail⟩ := hTail j H hH
  let I := Icc (-1:ℝ) 1
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (show I.Nonempty from ⟨0,by norm_num [I]⟩)
    (hF j).abs.continuousOn
  let B₀ := |F j z| * (2:ℝ)^H
  have hB : 0 ≤ B₀ := by dsimp [B₀]; positivity
  refine ⟨max C B₀,hC.trans (le_max_left _ _),fun x => ?_⟩
  by_cases hx : 1 ≤ |x|
  · have hlim : Tendsto (fun n => parameterCardinalityObservation j n x) atTop (𝓝 (F j x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hWindow j {x} isCompact_singleton ε hε,eventually_admissibleCardinalityParameters x]
        with n hh hacc
      obtain ⟨hn,p,rfl⟩ := hacc
      rw [parameterCardinalityObservation_eq j n hn p,Real.dist_eq]
      exact hh p (mem_singleton _)
    have Hlim : |F j x| ≤ C*(1+|x|)^(-H) := by
      apply le_of_tendsto hlim.abs
      filter_upwards [eventually_admissibleCardinalityParameters x] with n hh
      obtain ⟨hn,p,rfl⟩ := hh
      rw [parameterCardinalityObservation_eq j n hn p]
      exact tail n hn p hx
    exact Hlim.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hxI : x ∈ I := abs_le.mp (le_of_not_ge hx)
    have hExp : (2:ℝ)^(-H) ≤ (1+|x|)^(-H) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith only [le_of_not_ge hx]) (neg_nonpos.mpr hH)
    calc
      _ ≤ |F j z| := hmax hxI
      _ = B₀*(2:ℝ)^(-H) := by
        dsimp [B₀]; rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,mul_one]
      _ ≤ _ := mul_le_mul (le_max_right _ _) hExp (by positivity) (hB.trans (le_max_right _ _))

/-- The actual weighted and compact assertions of (2)–(3), apart
from the critical normalization and strict positivity of F₀.
All non-Lean inputs are the named spatial, rectangle and Fourier
statements, not asymptotic laws about the final profile. -/
theorem nearCritical_weighted_cardinality_profiles
    (spatial : JointSpatialFourierInputs) (fourier : ReferenceFourierInputs)
    (rectangles : ReferenceRectangleInputs) :
    ∃ F : ℕ → ℝ → ℝ, (∀ j, Continuous (F j)) ∧ (∀ x, 0 ≤ F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  obtain ⟨_,F,_,_,hF,hNonneg,hSmooth,hWindow,hFormula⟩ :=
    nearCritical_compact_cardinality_profiles spatial
  have hTail : CardinalityOutsideDecay := fun j _ hH =>
    outside_cardinalityDecay_of_reference_inputs fourier rectangles j hH
  exact ⟨F,hF,hNonneg,hSmooth,fun j _ hH => limitingCardinalityProfile_rapidDecay hF hWindow hTail j hH,
    fun j _ hH ε hε => weightedCardinality_of_finite_decay hWindow hTail j hH ε hε,hFormula⟩

#print axioms weightedCardinality_of_finite_decay
#print axioms nearCritical_weighted_cardinality_profiles

end KiwiLean.R404.Triangular

