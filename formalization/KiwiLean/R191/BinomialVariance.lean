import KiwiLean.R191.CapIncidence
import KiwiLean.R191.VisibleShells
import KiwiLean.R191.DyadicVariance

/-!
# R191 §§1–5: the visible-facet estimate and the variance transfer

Theorem `visible_facet_second_moment` is (8) for the actual Euclidean
uniform law and the supporting-cut event. It has no operator, probability,
or incidence estimate as an assumption.

The next two theorems prove (9) and the binomial upper bound for any
separately bounded measurable sample-set statistic with the deterministic
change estimate. They keep the classical wet comparison (2) explicit.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace KiwiLean.R191

variable {d n : ℕ} {K : Set (Ambient d)}

/-- Wet volume for the unit-volume ambient body. -/
def wetVolume (K : Set (Ambient d)) (t : ℝ) :=
  volume.real (wetPart volume K t)

/-- The single-scale version of the classical comparison (2) used below. -/
def WetComparison (K : Set (Ambient d)) (m : ℝ) (L : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → wetVolume K (r/m) ≤ L * r^d * wetVolume K (1/m)

/-- A single uniform coefficient for the first and second fibre moments. -/
def partnerFactor (d : ℕ) := max (capConstant d) ((capConstant d)^2)

theorem partnerFactor_nonneg (d : ℕ) : 0 ≤ partnerFactor d :=
  (sq_nonneg _).trans (le_max_right _ _)

/-- Concrete supplier of both (6) bounds for the tuple argument. -/
theorem euclidean_capMoments (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    {t : ℝ} (ht : 0 ≤ t) :
    CapMoments volume K t (wetVolume K t) (partnerFactor d) := by
  obtain ⟨h₂,h₁⟩ := capPartner_moments hd hK hc ht
  rw [mul_pow] at h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) measureReal_nonneg),
    h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) measureReal_nonneg)⟩

/-- Dimension-only constant in the visible-facet second moment. -/
def visibleFactor (d : ℕ) := momentFactor d (tupleConstant d) (partnerFactor d)

theorem visibleFactor_nonneg (d : ℕ) : 0 ≤ visibleFactor d :=
  momentFactor_nonneg _ _ (partnerFactor_nonneg d)

/-- **R191 (8)** on the uniform law, for any nonnegative threshold. For the
first shell the condition `nt ≤ 1` waives the lower cutoff. -/
theorem visible_facet_second_moment (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, shellCount d (facetEvent volume K t (n := n)) z ^ 2
      ∂(volume.restrict K).prod (iid (volume.restrict K) n)) ≤
      visibleFactor d * (1+n*t)^(2*d) * Real.exp (-(n*t/4)) * wetVolume K t :=
  facet_second_moment volume hK.isClosed hc hvol finrank_euclideanSpace_fin.symm hd hn ht
    measureReal_nonneg (partnerFactor_nonneg d) (euclidean_capMoments hd hK hc ht)

/-- Dyadic visible-facet counts. -/
def visibleShell (K : Set (Ambient d)) (n j : ℕ) :=
  shellCount d (facetEvent volume K ((2:ℝ)^j/n) (n := n))

theorem visibleShell_integrable_sq (hK : IsCompact K) (hvol : volume K = 1) (n j : ℕ) :
    Integrable (fun z => visibleShell K n j z ^ 2)
      ((volume.restrict K).prod (iid (volume.restrict K) n)) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  exact shellCount_integrable_sq _ (fun I _ => measurableSet_facetEvent volume _ hK.isClosed I)

theorem visibleShell_moment (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d ≤ n) (j : ℕ) :
    (∫ z, visibleShell K n j z ^ 2 ∂(volume.restrict K).prod (iid (volume.restrict K) n)) ≤
      visibleFactor d * (1+(2:ℝ)^j)^(2*d) * Real.exp (-((2:ℝ)^j/4)) *
        wetVolume K ((2:ℝ)^j/n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := visible_facet_second_moment hd hK hc hvol hn
    (show 0 ≤ (2:ℝ)^j/n by positivity)
  rw [mul_div_cancel₀ _ hn'.ne'] at he
  exact he

variable {F : Set (Ambient d) → ℝ} {a : ℕ} {L b : ℝ}

/-- The deterministic change estimate in §5, stated almost everywhere for
the actual sampling law. `a=1` for volume and `a=0` for a face count. -/
def ShellChange (K : Set (Ambient d)) (F : Set (Ambient d) → ℝ) (n a : ℕ) (b : ℝ) : Prop :=
  ∀ᵐ z ∂(volume.restrict K).prod (iid (volume.restrict K) n),
    |gain F n z| ≤ b/(n:ℝ)^a * shellMass volume K d z

/-- R191 (9) with an explicit scale-independent constant. -/
theorem add_one_moment_of_shellChange (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d ≤ n) (hL : 0 ≤ L)
    (hwet : WetComparison K n L) (h₁ : Regular F (n+1)) (h₀ : Regular F n)
    (hchange : ShellChange K F n a b) :
    (∫ z, gain F n z ^ 2 ∂(volume.restrict K).prod (iid (volume.restrict K) n)) ≤
      4 * shellFactor d * visibleFactor d * L * (b/(n:ℝ)^a)^2 * wetVolume K (1/n) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  exact dyadic_gain_bound _ d (n+1) (gain F n) (visibleShell K n)
    (fun j => wetVolume K ((2:ℝ)^j/n)) (visibleFactor_nonneg d) hL
    (show 0 ≤ wetVolume K (1/n) from measureReal_nonneg)
    (h₁.integrable_gain_sq h₀ _) (fun j _ => visibleShell_integrable_sq hK hvol n j)
    hchange (fun j _ => hwet _ (one_le_pow₀ (by norm_num)))
    (fun j _ => visibleShell_moment hd hK hc hvol hn j)

/-- Dimension-only multiplier apart from the supplied scale and change
constants. -/
def binomialFactor (d a : ℕ) (L b : ℝ) :=
  4 * shellFactor d * visibleFactor d * L * 2^d * (b*2^a)^2

/-- R191, binomial upper bound after the deterministic change step.
This consumes the checked Fourier, convex-geometric and probability
estimates; the classical scale comparison remains explicit. -/
theorem binomial_variance_of_shellChange (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d ≤ n) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hwet : WetComparison K ((n:ℝ)+1) L) (h₁ : Regular F (n+1)) (h₀ : Regular F n)
    (hchange : ShellChange K F n a b) :
    variance (sample F (n+1)) (iid (volume.restrict K) (n+1)) ≤
      binomialFactor d a L b * (((n:ℝ)+1) / (((n:ℝ)+1)^a)^2) *
        wetVolume K (1/((n:ℝ)+1)) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  exact binomial_variance_of_shells _ (by omega : 1 ≤ n) d (n+1) a (visibleShell K n)
    (wetVolume K) (visibleFactor_nonneg d) hL hb h₁ h₀ measureReal_nonneg hwet
    (fun j _ => visibleShell_integrable_sq hK hvol n j) hchange
    (fun j _ => visibleShell_moment hd hK hc hvol hn j)

end KiwiLean.R191
