import KiwiLean.P5a.DualCenter
import KiwiLean.P5a.DualLocal

/-! Any nonzero-a.s. centered finite-variance law admits a single
coupling supporting all local comparisons, uniformly in the crossing
size, bin width and number of samples. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory Set
noncomputable section

def LocalBounds (μ : Measure ℝ) (π : Measure Proposal) (W : ℝ) : Prop :=
  (∀ (R : ℝ) (n : ℕ) (f : ℝ → ℝ), Test f → ∀ z, land π R n f z ≤ free μ n f z) ∧
  ∀ (R L : ℝ), 0 < L → 5*L ≤ R → ∀ (n : ℕ) (f : ℝ → ℝ), Test f →
    ∀ z, |z| ≤ 2*L → ∀ C c t : ℝ, 0 ≤ t →
    (∀ w, free μ n f w ≤ C*t) → c*t ≤ free μ (n+n) f z →
    4*C*(n*W) ≤ c*L^2 → c*t/2 ≤ land π R (n+n) f z

theorem canonical_one_hit_coupling {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Moments μ) (hz : ∀ᵐ x ∂μ, x ≠ 0) :
    ∃ m W : ℝ, Balanced (negPart μ) (posPart μ) m ∧
      singleLaw (biased (negPart μ) (posPart μ) m) = μ ∧ 0 ≤ W ∧
      LocalBounds μ (biased (negPart μ) (posPart μ) m) W := by
  obtain ⟨m,h,he⟩ := canonical_proposals hμ.first hμ.mean hz
  let π := biased (negPart μ) (posPart μ) m
  let : IsProbabilityMeasure π := h.probability
  have hp : ∀ᵐ p ∂π, live p := h.live_biased
  change singleLaw π = μ at he
  have ha : Integrable (fun x ↦ x^2) (negPart μ) := by
    unfold negPart
    have hm : Measurable (fun x : ℝ ↦ x^2) := by fun_prop
    rw [integrable_map_measure hm.aestronglyMeasurable
      (measurable_neg : Measurable (fun x : ℝ ↦ -x)).aemeasurable]
    have h₂ : Integrable (fun x ↦ x^2) (μ.restrict (Iic 0)) := hμ.second.integrableOn
    simpa [Function.comp_def] using h₂
  have hb : Integrable (fun x ↦ x^2) (posPart μ) := hμ.second.integrableOn
  let V := max (∫ x, x^2 ∂negPart μ) (∫ x, x^2 ∂posPart μ)
  have hv : 0 ≤ V := (integral_nonneg (μ := negPart μ)
    (fun x ↦ sq_nonneg x)).trans (le_max_left _ _)
  have hk := div_nonneg hv h.pos.le
  refine ⟨m,cost μ (V/m),h,he,cost_nonneg μ hk,?_,?_⟩
  · intro R n f hf z
    have hh := land_le_free hp hf R n z
    rw [he] at hh
    exact hh
  intro R L hL hr n f hf z hz' C c t ht hu hl hs
  have hi : Interior (singleLaw π) π (discount V m L) L :=
    interior_rule h ha hb (le_max_left _ _) (le_max_right _ _) hL
  rw [he] at hi
  exact one_hit hp hμ (discount_test hv h.pos hL) hf hi hL hr hk
    (discount_cost h.pos hL V) n hz' ht hu hl hs

theorem one_hit_coupling {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Moments μ) (hz : ∀ᵐ x ∂μ, x ≠ 0) :
    ∃ (π : Measure Proposal) (W : ℝ),
      IsProbabilityMeasure π ∧ (∀ᵐ p ∂π, live p) ∧ singleLaw π = μ ∧
      0 ≤ W ∧ LocalBounds μ π W := by
  obtain ⟨m,W,h,he,hW,hb⟩ := canonical_one_hit_coupling hμ hz
  exact ⟨biased (negPart μ) (posPart μ) m,W,h.probability,h.live_biased,he,hW,hb⟩

#print axioms canonical_one_hit_coupling
#print axioms one_hit_coupling
end
end KiwiLean.P5a.Crossing.Dual.Local
