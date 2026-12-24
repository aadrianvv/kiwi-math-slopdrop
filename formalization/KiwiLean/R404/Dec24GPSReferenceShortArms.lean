import KiwiLean.R404.Dec24GPSOffsetCoefficient

/-! No fitted upper bound on the reference coefficient: every
conditioned occupied site in the inner block pays a short iid arm on a
region which can be independently resampled without changing the
reaching law. This holds for *all* the sites of any chosen pattern. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal

theorem reference_fresh_pattern {ℓ : ℝ} (lp : 1≤ℓ) {U A : Set Site} (dom : Domain U)
    (fr : inner ℓ ⊆ U) (near : A ⊆ disk ℓ) :
    (reachLaw U (100*ℓ)).real (occupiedSites U A) ≤ (siteLaw critical).real (freshSites (49*ℓ) A) := by
  let μ:=reachLaw U (100*ℓ)
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp
    (reach_pos dom (by linarith : 0≤100*ℓ))).1.ne'
  have mp:=refreshed_marginal (J:=μ) (g:=id) dom lp (MeasurePreserving.id μ)
  rw [←mp.measureReal_preimage (occupiedSites_measurable dom.1 A).nullMeasurableSet]
  have sub : (refreshed ℓ (id:Config→Config)) ⁻¹' occupiedSites U A ⊆
      (univ : Set Config) ×ˢ freshSites (49*ℓ) A := by
    intro w h
    exact ⟨mem_univ _,fun z hz => refreshed_occupation_forces_fresh_arm lp fr (near hz) (h z hz)⟩
  apply (measureReal_mono sub (measure_ne_top _ _)).trans_eq
  rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul];rfl

theorem reference_short_arm {ℓ : ℝ} (lp : 1≤ℓ) {U : Set Site} (dom : Domain U)
    (fr : inner ℓ ⊆ U) {z : Site} (near : z∈disk ℓ) :
    (reachLaw U (100*ℓ)).real (occupiedSites U {z}) ≤ diskProb (49*ℓ) := by
  simpa only [show freshSites (49*ℓ) {z}=freshArm (49*ℓ) z by ext w; simp [freshSites],
    freshArm_probability] using reference_fresh_pattern lp dom fr (Set.singleton_subset_iff.mpr near)

#print axioms reference_short_arm
end KiwiLean.R404.GPSOccupation
end
