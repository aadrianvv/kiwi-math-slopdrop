import KiwiLean.R398.CircuitRecordCouple

/-! Any test wholly inside a selected enclosing circuit has exactly the
same law under a wired exterior record as under product measure
conditioned on reaching that circuit from the target disk. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal
noncomputable section

def insideProjection (I : Set Site) (G : Set Config) : Set (I → Bool) :=
  {b | joinBits I ((fun _ => false),b) ∈ G}

theorem join_preimage_insideProjection {I : Set Site} {G : Set Config} (loc : SiteLocal I G) :
    joinBits I ⁻¹' G = univ ×ˢ insideProjection I G := by
  ext p
  let ω := joinBits I p
  let ξ := joinBits I ((fun _ => false),p.2)
  change ω ∈ G ↔ p.1 ∈ univ ∧ ξ ∈ G
  simp only [mem_univ,true_and]
  exact loc (fun s hs => by simp [ω,ξ,joinBits,hs])

theorem conditional_insideFactor {I : Set Site} (fI : I.Finite) (L : ℝ) :
    (siteLaw critical)[|insideReach I L] =
      Measure.map (joinBits I) ((restrictedLaw Iᶜ).prod ((restrictedLaw I)[|insideRecord I L])) := by
  have mp := join_preserves I
  have hI := (insideReach_local I L).measurableSet fI
  have he := join_preimage_insideProjection (insideReach_local I L)
  change joinBits I ⁻¹' insideReach I L = univ ×ˢ insideRecord I L at he
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_right,Measure.map_smul _ mp.measurable.aemeasurable]
  have h := Measure.prod_restrict (μ := restrictedLaw Iᶜ) (ν := restrictedLaw I)
    univ (insideRecord I L)
  rw [Measure.restrict_univ,← he] at h
  rw [h,← Measure.restrict_map mp.measurable hI,mp.map_eq]
  have hm := Measure.map_apply mp.measurable (μ := (restrictedLaw Iᶜ).prod (restrictedLaw I)) hI
  rw [mp.map_eq,he,Measure.prod_prod,measure_univ,one_mul] at hm
  rw [hm]

theorem conditional_record_inside_probability {C : LatticeCycle} {U : Set Site} {L : ℝ} {E G : Set Config}
    (fU : U.Finite) (sur : C.Surrounds 0) (subU : C.inside 0 ⊆ U) (subL : disk L ⊆ C.inside 0)
    (locE : SiteLocal (C.inside 0)ᶜ E) (mE : MeasurableSet E)
    (white : ∀ ω ∈ E, C.vertices ⊆ openSites ω)
    (posE : siteLaw critical (reach U L ∩ E) ≠ 0)
    (locG : SiteLocal (C.inside 0) G) (mG : MeasurableSet G) :
    ((reachLaw U L)[|E]).real G = ((siteLaw critical)[|insideReach (C.inside 0) L]).real G := by
  let I := C.inside 0
  have fI : I.Finite := by
    obtain ⟨r,hr⟩ := sur.2
    exact (finite_boxAround 0 r).subset hr
  have he := join_preimage_circuit_record sur subU subL locE white
  have mp := join_preserves I
  have hnorm : restrictedLaw Iᶜ (outsideRecord C U E) ≠ 0 := by
    have hh := Measure.map_apply mp.measurable (μ := (restrictedLaw Iᶜ).prod (restrictedLaw I))
      ((reach_measurable fU L).inter mE)
    rw [mp.map_eq,he,Measure.prod_prod] at hh
    exact (mul_ne_zero_iff.mp (hh ▸ posE)).1
  let : IsProbabilityMeasure ((restrictedLaw Iᶜ)[|outsideRecord C U E]) :=
    cond_isProbabilityMeasure hnorm
  rw [conditional_circuit_record_factor fU sur subU subL locE mE white,conditional_insideFactor fI,
    measureReal_def,measureReal_def,Measure.map_apply (joinBits_measurable _) mG,
    Measure.map_apply (joinBits_measurable _) mG,join_preimage_insideProjection locG,
    Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ]

end
end KiwiLean.R398.Arm
