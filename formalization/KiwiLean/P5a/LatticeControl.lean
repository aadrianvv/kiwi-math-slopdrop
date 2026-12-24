import KiwiLean.P5a.LatticeSpan
import KiwiLean.P5a.LatticeScheme
import KiwiLean.P5a.LaunchControl
import KiwiLean.P5a.LaunchEnvelope

/-! Fix the radius only after obtaining the forest's universal safety
budget. The resulting success constant is uniform in the forest scale. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup MeasureTheory Set Local Launch Filter
noncomputable section

theorem purchase_radius {μ : Measure ℝ} [IsProbabilityMeasure μ] {d K : ℝ}
    (hm : Moments μ) (hz : ∀ᵐ x ∂μ, x ≠ 0)
    (hd : 0 < d) (hl : ∀ᵐ x ∂μ, x ∈ zmultiples d) (hK : 0 ≤ K) :
    ∃ (π : Measure Proposal) (h R γ : ℝ),
      IsProbabilityMeasure π ∧ (∀ᵐ p ∂π, live p) ∧ singleLaw π = μ ∧
      0 < h ∧ h ≤ R ∧ 1 ≤ R ∧ (∀ᵐ x ∂μ, x ∈ zmultiples h) ∧
      0 < γ ∧ Purchases π h R K γ := by
  obtain ⟨m,h,hb,he,hh,hx,hret⟩ := lattice_returns hm hz hd hl
  let π := biased (negPart μ) (posPart μ) m
  let : IsProbabilityMeasure π := hb.probability
  have hp : ∀ᵐ p ∂π, live p := hb.live_biased
  have hi : Integrable envelope π := canonical_envelope hm.second hb
  obtain ⟨M,_,hM⟩ := near_mass π
  have hs := controlled_launch hp hi (show (0:ℝ) < 1/5 by norm_num) hK
  obtain ⟨R,hr,hc,hr₁,hr₂,hr₃⟩ := (hret.and (hs.and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop h).and (eventually_ge_atTop (5*M)))))).exists
  rw [show 1/5 * R = R/5 by ring] at hc
  obtain ⟨c,hc',hw⟩ := winner_chance hp (by linarith : 0 < R) (by linarith : M ≤ R/5) hM hr
  refine ⟨π,h,R,c/2,inferInstance,hp,he,hh,hr₂,hr₁,hx,half_pos hc',?_⟩
  intro N k hk w hu hgood
  refine le_trans ?_ (hw N k w hu)
  have he' := mul_le_mul_of_nonneg_left (hc N k hk w hgood) hc'.le
  rw [pow_succ] at he'
  exact le_trans (le_of_eq (by ring)) he'

#print axioms purchase_radius
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
