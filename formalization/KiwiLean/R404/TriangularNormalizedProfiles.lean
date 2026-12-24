import KiwiLean.R404.TriangularWeightedProfiles
import KiwiLean.R404.TriangularCriticalNormalization

/-! R404: the weighted scaling-window estimates and their exact
critical normalization, conditional on the explicit spatial, rectangle,
Fourier and critical cumulative inputs. Strict positivity of the
profile outside the critical point is a separate argument. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace KiwiLean.R404.Triangular

/-- Upgrade the checked outside-window (13) to the whole set of
probabilities. The compact part uses only the actual (2) and the
trivial finite-mesh probability bound. -/
theorem full_cardinalityDecay_of_window_and_outside {F : ℕ → ℝ → ℝ}
    (hF : ∀ j, Continuous (F j)) (window : CardinalityWindowLimit F)
    (tail : CardinalityOutsideDecay) (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ n : ℕ, 2 ≤ n → ∀ p : Set.Icc (0:ℝ) 1,
      |scaledCardinalityDiff j n p| ≤ B*(1+|cardinalityParameter n p|)^(-H) := by
  obtain ⟨A,hA,hout⟩ := tail j H hH
  let I := Icc (-1:ℝ) 1
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (show I.Nonempty from ⟨0,by norm_num [I]⟩)
    (hF j).abs.continuousOn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (window j I isCompact_Icc 1 zero_lt_one)
  let η := 1+sizeExponent+(j:ℝ)
  have he : 0 ≤ η := by dsimp [η]; rw [sizeExponent_eq]; positivity
  let M := max (1+|F j z|) (((N:ℝ)+1)^η*(2:ℝ)^j)
  have hM : 0 ≤ M := (by positivity : 0 ≤ 1+|F j z|).trans (le_max_left _ _)
  let B₀ := M*(2:ℝ)^H
  have hb₀ : 0 ≤ B₀ := mul_nonneg hM (by positivity)
  refine ⟨max A B₀,hA.trans (le_max_left _ _),fun n hn p => ?_⟩
  let x := cardinalityParameter n p
  by_cases hx : 1 ≤ |x|
  · exact (hout n hn p hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hxI : x ∈ I := abs_le.mp (le_of_not_ge hx)
    have hK : |scaledCardinalityDiff j n p| ≤ M := by
      by_cases h : N ≤ n
      · calc
          _ ≤ |scaledCardinalityDiff j n p-F j x|+|F j x| := by
            exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
          _ ≤ 1+|F j z| := add_le_add (hN n h p hxI).le (hz hxI)
          _ ≤ _ := le_max_left _ _
      · have hk : (n:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (show n ≤ N+1 by omega)
        have hd := diff_abs_le_of_pointBound (fullVolumeMass p) j n 1
          (fun k _ => (abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ fullVolumeMass p k)).trans_le
            measureReal_le_one) n le_rfl
        rw [mul_one] at hd
        rw [scaledCardinalityDiff,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg n) hk he) hd (abs_nonneg _) (by positivity)).trans
          (le_max_right _ _)
    have hdecay : (2:ℝ)^(-H) ≤ (1+|x|)^(-H) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [le_of_not_ge hx]) (neg_nonpos.mpr hH)
    calc
      _ ≤ M := hK
      _ = B₀*(2:ℝ)^(-H) := by
        dsimp [B₀]; rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,mul_one]
      _ ≤ _ := mul_le_mul (le_max_right _ _) hdecay (by positivity) (hb₀.trans (le_max_right _ _))

/-- The actual uniform finite-size envelope (13), including both the
compact scaling window and its complement. -/
theorem full_cardinalityDecay_of_reference_inputs
    (spatial : JointSpatialFourierInputs) (fourier : ReferenceFourierInputs)
    (rectangles : ReferenceRectangleInputs) (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ n : ℕ, 2 ≤ n → ∀ p : Set.Icc (0:ℝ) 1,
      |scaledCardinalityDiff j n p| ≤ B*(1+|cardinalityParameter n p|)^(-H) := by
  obtain ⟨_,F,_,_,hF,_,_,hWindow,_⟩ := nearCritical_compact_cardinality_profiles spatial
  exact full_cardinalityDecay_of_window_and_outside hF hWindow
    (fun j _ hH => outside_cardinalityDecay_of_reference_inputs fourier rectangles j hH) j hH

/-- Eq. (1) with its exact critical normalization and the complete
weighted derivative family (2)–(3), with positivity still separate. -/
theorem nearCritical_weighted_normalized_profiles
    (spatial : JointSpatialFourierInputs) (fourier : ReferenceFourierInputs)
    (rectangles : ReferenceRectangleInputs) {cV : ℝ} (priorVolume : CriticalCumulativeLimit cV) :
    ∃ F : ℕ → ℝ → ℝ, (∀ j, Continuous (F j)) ∧ (∀ x, 0 ≤ F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧ F 0 0 = sizeExponent*cV ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      (∀ H : ℝ, 0 ≤ H → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  obtain ⟨F,hF,hn,hs,hr,hw,hD⟩ := nearCritical_weighted_cardinality_profiles spatial fourier rectangles
  have h0 : F 0 0 = sizeExponent*cV := by
    refine critical_profile_normalization_of_window (F := F) (fun ε hε => ?_) priorVolume
    filter_upwards [hw 0 0 le_rfl (ε/2) (half_pos hε)] with n h
    have H := h criticalAtomParameter
    simp only [cardinalityParameter,criticalAtomParameter,sub_self,zero_mul,abs_zero,add_zero,
      Real.rpow_zero,one_mul] at H
    exact H.trans_lt (half_lt_self hε)
  refine ⟨F,hF,hn,hs,h0,hr,hw,?_,hD⟩
  intro H hH ε hε
  filter_upwards [hw 0 H hH ε hε,eventually_gt_atTop (0:ℕ)] with n h hn p
  simpa only [scaled_clusterNumber_eq p n hn] using h p

#print axioms full_cardinalityDecay_of_reference_inputs
#print axioms nearCritical_weighted_normalized_profiles

end KiwiLean.R404.Triangular

