import KiwiLean.R404.TriangularReservoirStripAttachment
import KiwiLean.R404.TriangularFreshTrialConditioning

/-! A one-strip success bound for a prescribed annular circuit, followed by
independence and exact Laplace accounting across its disjoint fresh strips. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace LatticeCycle

variable (Γ : LatticeCycle)

theorem wiredStripAttachment_probability_of_three_tests {center : Site}
    {t : ℕ} (ht : 20 ≤ t) (column : ℤ) (peak z : Site)
    (hp : peak ∈ Γ.vertices) (hcol : |peak.1-column| ≤ 2*(t : ℤ))
    (hclose : latticeDist peak z ≤ 5*t)
    (hout : ∃ a ∈ Γ.vertices, a ∉ boxAround peak (11*t))
    (hFresh : boxAround z t ⊆ Γ.wiredStripCore center t column)
    (hFin : (Γ.inside center).Finite)
    (p : Set.Icc (0:ℝ) 1) {c₁ c₂ c₃ : ℝ} (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hs : c₁ ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (smallCircuitTrial (stripTrialDomain t column peak) z t))
    (hl : c₂ ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (largeCircuitTrial (stripTrialDomain t column peak) peak t))
    (hb : c₃ ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (bridgeWalkTrial (stripTrialDomain t column peak) peak z t)) :
    c₁*c₂*c₃ ≤ (colorsOnLaw (Γ.wiredStripCore center t column) p).real
      (Γ.wiredStripAttachment center t column z) := by
  let S := stripTrialDomain t column peak
  let A := smallCircuitTrial S z t
  let B := largeCircuitTrial S peak t
  let C := bridgeWalkTrial S peak z t
  let _ : Fintype S := (finite_stripTrialDomain t column peak).fintype
  let μ := colorsOnLaw S p
  have hpos : c₁*c₂*c₃ ≤ μ.real A * μ.real B * μ.real C :=
    mul_le_mul (mul_le_mul hs hl h₂ measureReal_nonneg) hb h₃ (by positivity)
  have hh : μ.real A * μ.real B * μ.real C ≤ μ.real (A ∩ B ∩ C) :=
    finiteColorLaw_harris_three p
      (smallCircuitTrial_increasing S z t) (largeCircuitTrial_increasing S peak t)
      (bridgeWalkTrial_increasing S peak z t)
  have hmap : (siteLaw p).real (readColors S ⁻¹' (A ∩ B ∩ C)) = μ.real (A ∩ B ∩ C) := by
    rw [← map_measureReal_apply (measurePreserving_readColors S p).measurable
      (Set.to_countable _).measurableSet,(measurePreserving_readColors S p).map_eq]
  have hsub : readColors S ⁻¹' (A ∩ B ∩ C) ⊆ fullStripAttachmentTest t column peak z := by
    intro ω hω
    have hω' : readColors S ω ∈ A ∩ B ∩ C := hω
    obtain ⟨⟨⟨D,hD⟩,⟨L,hL,hAnn,hLo⟩⟩,⟨x,hx,y,hy,hw⟩⟩ := hω'
    have hU : localOpenSites S (readColors S ω) ⊆ openSites ω ∩ wideStrip t column := by
      rw [localOpenSites_read]
      exact fun _ hh => ⟨hh.1,hh.2.2⟩
    exact ⟨D,L,hD.trans (hU.trans Set.inter_subset_left),hL,hAnn,
      hLo.trans (hU.trans Set.inter_subset_left),x,hx,y,hy,hw.mono hU⟩
  have hsub' := hsub.trans (Γ.fullStripAttachmentTest_subset_wired ht column peak z
    hp hcol hclose hout hFresh)
  have hmap' : (siteLaw p).real (readColors (Γ.wiredStripCore center t column) ⁻¹'
      Γ.wiredStripAttachment center t column z) =
      (colorsOnLaw (Γ.wiredStripCore center t column) p).real
        (Γ.wiredStripAttachment center t column z) := by
    rw [← map_measureReal_apply (measurePreserving_readColors _ p).measurable
      (Γ.measurableSet_wiredStripAttachment center t column z hFin),
      (measurePreserving_readColors _ p).map_eq]
  exact (hpos.trans hh).trans (hmap ▸ ((measureReal_mono hsub' (measure_ne_top _ _)).trans_eq hmap'))

end LatticeCycle

theorem independent_wiredStrip_tests {ι : Type*} [Fintype ι]
    (p : Set.Icc (0:ℝ) 1) (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (E : (i : ι) → Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i)) :
    iIndepSet (freshTrialEvent D E) (siteLaw p) := by
  have he : exteriorTrialRecord D hD (Set.univ : Set (maskBlock D (none : Option ι) → Bool)) =
      Set.univ := by ext ω; simp [exteriorTrialRecord]
  simpa only [he,cond_univ] using conditional_freshTrial_independent p D hD
    (T := Set.univ) MeasurableSet.univ (by rw [he,measure_univ]; exact one_ne_zero) E hE

theorem wiredStrip_laplace_le {ι : Type*} [Fintype ι]
    (p : Set.Icc (0:ℝ) 1) (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (E : (i : ι) → Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i))
    {s q : ℝ} (hs : 0 ≤ s) (h : ∀ i, q ≤ (colorsOnLaw (D i) p).real (E i))
    {N : Config → ℝ} (hN : AEStronglyMeasurable N (siteLaw p))
    (hdom : ∀ᵐ ω ∂siteLaw p, trialCount (freshTrialEvent D E) ω ≤ N ω)
    {z : ℂ} (hPhase : ‖z‖ ≤ ∫ ω, Real.exp (-s*N ω) ∂siteLaw p) :
    ‖z‖ ≤ Real.exp (-(1-Real.exp (-s))*q*(Fintype.card ι)) := by
  have hMeas (i : ι) : MeasurableSet (freshTrialEvent D E i) :=
    (hE i).preimage (measurePreserving_readColors (D i) p).measurable
  apply retained_trials_characteristic_le hMeas (independent_wiredStrip_tests p D hD E hE)
    hs ?_ hN hdom hPhase
  intro i
  have he : (siteLaw p).real (freshTrialEvent D E i) = (colorsOnLaw (D i) p).real (E i) := by
    rw [freshTrialEvent, ← map_measureReal_apply (measurePreserving_readColors (D i) p).measurable
      (hE i),(measurePreserving_readColors (D i) p).map_eq]
  exact (h i).trans_eq he.symm

#print axioms LatticeCycle.wiredStripAttachment_probability_of_three_tests
#print axioms wiredStrip_laplace_le
end KiwiLean.R404.Triangular
