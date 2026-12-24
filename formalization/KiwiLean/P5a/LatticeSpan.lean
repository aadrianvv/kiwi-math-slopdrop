import KiwiLean.P5a.LatticeReturn

/-! The canonical proposal law works at every sufficiently large fixed
radius. In contrast with the density case, the number of possible
delays and the lower probability may depend on that fixed radius. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup MeasureTheory Set Local Filter
noncomputable section

theorem lattice_returns {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℝ}
    (hm : Moments μ) (hz : ∀ᵐ x ∂μ, x ≠ 0)
    (hd : 0 < d) (hl : ∀ᵐ x ∂μ, x ∈ zmultiples d) :
    ∃ m h : ℝ, Balanced (negPart μ) (posPart μ) m ∧
      singleLaw (biased (negPart μ) (posPart μ) m) = μ ∧
      0 < h ∧ (∀ᵐ x ∂μ, x ∈ zmultiples h) ∧
      ∀ᶠ R : ℝ in atTop, Returns (biased (negPart μ) (posPart μ) m) h R (R/5) := by
  obtain ⟨h,hh,ha,hb,hx⟩ := atom_span hm hz hd hl
  obtain ⟨m,hbals,he⟩ := canonical_proposals hm.first hm.mean hz
  let π := biased (negPart μ) (posPart μ) m
  let : IsProbabilityMeasure π := hbals.probability
  have hp : ∀ᵐ p ∂π, live p := hbals.live_biased
  change singleLaw π = μ at he
  have hi : Integrable (fun x ↦ x^2) (negPart μ) := by
    unfold negPart
    have hg : Measurable (fun x : ℝ ↦ x^2) := by fun_prop
    rw [integrable_map_measure hg.aestronglyMeasurable
      (measurable_neg : Measurable (fun x : ℝ ↦ -x)).aemeasurable]
    have h₂ : Integrable (fun x ↦ x^2) (μ.restrict (Iic 0)) := hm.second.integrableOn
    simpa [Function.comp_def] using h₂
  have hj : Integrable (fun x ↦ x^2) (posPart μ) := hm.second.integrableOn
  let V := max (∫ x, x^2 ∂negPart μ) (∫ x, x^2 ∂posPart μ)
  have hv : 0 ≤ V := (integral_nonneg (μ := negPart μ)
    (fun x ↦ sq_nonneg x)).trans (le_max_left _ _)
  have hI (L : ℝ) (hL : 0 < L) : Interior μ π (discount V m L) L := by
    have h' : Interior (singleLaw π) π (discount V m L) L :=
      interior_rule hbals hi hj (le_max_left _ _) (le_max_right _ _) hL
    rwa [he] at h'
  exact ⟨m,h,hbals,he,hh,hx,return_words hh
    (word_shift hp hbals.pos hv hI ha) (word_shift hp hbals.pos hv hI hb)⟩

#print axioms lattice_returns
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
