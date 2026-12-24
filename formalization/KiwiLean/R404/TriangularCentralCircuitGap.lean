import KiwiLean.R404.TriangularCentralConditioning
import KiwiLean.R404.FiniteBernoulliMonotoneCoupling

/-! R404: actual monotone central resampling and the wired phase window
from a positive closed-shield probability plus ordinary origin-arm
estimates up to scale. This removes the central coupling and all
difference-moment, two-point and core-count hypotheses. It does not
prove the positive probability of an eligible planar shield. -/

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular.ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Actual monotone resampling of central Bernoulli bits under the
decreasing shield event, with a single shared exterior configuration. -/
theorem exists_resampling_of_coreShield {i : ι} (hfin : (G.interior i).Finite)
    (D : Set Site) (A : Finset Site) (p : Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) (hprob : c ≤ (G.coreLaw i D p).real (G.coreShield i D A)) :
    ∃ Γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)),
      IsProbabilityMeasure Γ ∧ Measure.map Prod.fst Γ = G.interiorLaw i p ∧
      Measure.map Prod.snd Γ ≤ ENNReal.ofReal (1/c) • G.interiorLaw i p ∧
      (∀ᵐ w ∂Γ, ∀ a : G.interior i, a.val ∉ D → w.1 a = w.2 a) ∧
      (∀ᵐ w ∂Γ, ∀ a, w.2 a = true → w.1 a = true) ∧
      (∀ᵐ w ∂Γ, G.ClosedShield i w.2 A) := by
  let _ : Fintype (G.interior i) := hfin.fintype
  let T := G.coreShield i D A
  have hpos : finiteColorLaw p T ≠ 0 := by
    intro hn
    have hh : (G.coreLaw i D p).real T = 0 := by
      change (finiteColorLaw p T).toReal = 0
      rw [hn,ENNReal.toReal_zero]
    linarith
  have hdown : DownwardColors T := by
    intro a b ha hm
    exact G.coreShield_downward hm ha
  obtain ⟨γ,hγ,hfirst,hsecond,hmon⟩ := finiteColorLaw_monotone_coupling p T hpos hdown
  exact G.exists_resampling_of_coreShield_coupling hfin D A p hc hprob γ hfirst hsecond hmon

/-- FISHER (5) with no assumed coupling: for each genuine wired
separator, an ordinary one-arm estimate at the origin on scales at
most 3t and a positive closed-shield probability suffice. The
geometric verification and RSW lower bound of the shield event remain
outside this theorem. -/
theorem wiredMassLaw_phaseCoupling_of_originArm_and_shield
    {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site) (p : Set.Icc (0 : ℝ) 1)
    (hInterior : G.interior i ⊆ boxAround center t)
    (hCore : boxAround center (t/20) ⊆ G.interior i)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b)
    {c K k : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hk : 0 < k)
    (hShield : c ≤ (G.coreLaw i (boxAround center (t/4)) p).real
      (G.coreShield i (boxAround center (t/4)) (reservoirCore center t)))
    (harmUpper : ∀ (L : ℕ), 0 < L → L ≤ 3*t →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent))
    (harmLower : k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω})
    {θ b : ℝ}
    (hθlo : b ≤ |θ| * ((coreFirstConstant k/2) * (t : ℝ)^volumeExponent))
    (hθhi : |θ| *
      (resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K) *
        (t : ℝ)^volumeExponent) ≤ Real.pi) :
    PhaseCouplingCertificate (G.wiredMassLaw i p) θ b (1/c)
      (resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2) := by
  have hfin := (finite_boxAround center t).subset hInterior
  obtain ⟨γ,hγ,hfirst,hsecond,hag,hmon,hshield⟩ := G.exists_resampling_of_coreShield hfin
    (boxAround center (t/4)) (reservoirCore center t) p hc hShield
  refine G.wiredMassLaw_phaseCoupling_of_oneArm ht center p hInterior hCore hBoundary γ hfirst hsecond
    hag hmon hshield hK hk ?_ ?_ hθlo hθhi
  · intro x L hL hLt
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius hL]
    exact harmUpper L hL hLt
  · intro x _
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius (by omega : 0 < 3*t)]
    exact harmLower

#print axioms exists_resampling_of_coreShield
#print axioms wiredMassLaw_phaseCoupling_of_originArm_and_shield

end KiwiLean.R404.Triangular.ReservoirGeometry
