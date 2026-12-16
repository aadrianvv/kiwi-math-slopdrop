import KiwiLean.R398.CircuitRecord

/-! Two matching selected-circuit records can be coupled with a shared
interior. This is a genuine coupling of the conditional laws, not a
claim that unconditional marginal interiors can simply be identified. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal
noncomputable section

def fixedCircuitSuccess (C : LatticeCycle) (U V : Set Site) : Set (Config × Config) :=
  {p | WiredCircuit C U p.1 ∧ WiredCircuit C V p.2 ∧ Set.EqOn p.1 p.2 (C.inside 0)}

theorem measurableSet_fixedCircuitSuccess (C : LatticeCycle) {U V : Set Site}
    (fU : U.Finite) (fV : V.Finite) : MeasurableSet (fixedCircuitSuccess C U V) := by
  have he : fixedCircuitSuccess C U V =
      Prod.fst ⁻¹' {ω | WiredCircuit C U ω} ∩ Prod.snd ⁻¹' {ω | WiredCircuit C V ω} ∩
        ⋂ x : C.inside 0, {p : Config×Config | p.1 x.val = p.2 x.val} := by
    ext p
    simp only [fixedCircuitSuccess,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter,Set.EqOn,
      Subtype.forall]
    exact and_assoc.symm
  rw [he]
  refine (((measurableSet_wiredCircuit C fU).preimage measurable_fst).inter
    ((measurableSet_wiredCircuit C fV).preimage measurable_snd)).inter (MeasurableSet.iInter ?_)
  intro x
  exact measurableSet_eq_fun ((measurable_pi_apply x.val).comp measurable_fst)
    ((measurable_pi_apply x.val).comp measurable_snd)

theorem sharedCircuit_of_fixedCircuitSuccess {C : LatticeCycle} {U V A : Set Site}
    (hA : A ⊆ C.inside 0) {p : Config×Config} (h : p ∈ fixedCircuitSuccess C U V) :
    SharedCircuit A U V p.1 p.2 := ⟨C,hA,h.1,h.2.1,fun _ hx _ => h.2.2 hx⟩

private theorem positive_record_masses {C : LatticeCycle} {U : Set Site} {L : ℝ} {E : Set Config}
    (fU : U.Finite) (sur : C.Surrounds 0) (subU : C.inside 0 ⊆ U) (subL : disk L ⊆ C.inside 0)
    (loc : SiteLocal (C.inside 0)ᶜ E) (mE : MeasurableSet E)
    (white : ∀ ω ∈ E, C.vertices ⊆ openSites ω)
    (pos : siteLaw critical (reach U L ∩ E) ≠ 0) :
    restrictedLaw (C.inside 0)ᶜ (outsideRecord C U E) ≠ 0 ∧
      restrictedLaw (C.inside 0) (insideRecord (C.inside 0) L) ≠ 0 := by
  let I := C.inside 0
  have mp := join_preserves I
  have hh : siteLaw critical (reach U L ∩ E) = restrictedLaw Iᶜ (outsideRecord C U E) *
      restrictedLaw I (insideRecord I L) := by
    rw [← mp.map_eq,Measure.map_apply mp.measurable ((reach_measurable fU L).inter mE),
      join_preimage_circuit_record sur subU subL loc white,Measure.prod_prod]
  rw [hh,mul_ne_zero_iff] at pos
  exact pos

private theorem cond_apply_self_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {E : Set X} (mE : MeasurableSet E) (pos : μ E ≠ 0) :
    (μ[|E]) E = 1 := by
  rw [cond_apply mE,inter_self,ENNReal.inv_mul_cancel pos (measure_ne_top μ E)]

/-- Couple any two positive records whose selected circuit is C.
The output is supported on actual shared wired-circuit pairs, with
identical colors on the whole strict interior. -/
theorem conditional_record_coupling {C : LatticeCycle} {U V : Set Site} {L : ℝ}
    {E F : Set Config} (fU : U.Finite) (fV : V.Finite) (sur : C.Surrounds 0)
    (subU : C.inside 0 ⊆ U) (subV : C.inside 0 ⊆ V) (subL : disk L ⊆ C.inside 0)
    (locE : SiteLocal (C.inside 0)ᶜ E) (locF : SiteLocal (C.inside 0)ᶜ F)
    (mE : MeasurableSet E) (mF : MeasurableSet F)
    (whiteE : ∀ ω ∈ E, C.vertices ⊆ openSites ω)
    (whiteF : ∀ ω ∈ F, C.vertices ⊆ openSites ω)
    (posE : siteLaw critical (reach U L ∩ E) ≠ 0)
    (posF : siteLaw critical (reach V L ∩ F) ≠ 0) :
    ∃ J : Measure (Config × Config), IsProbabilityMeasure J ∧
      MeasurePreserving Prod.fst J ((reachLaw U L)[|E]) ∧
      MeasurePreserving Prod.snd J ((reachLaw V L)[|F]) ∧ J (fixedCircuitSuccess C U V)ᶜ = 0 := by
  let I := C.inside 0
  let EO := outsideRecord C U E
  let FO := outsideRecord C V F
  let LI := insideRecord I L
  let μE := (restrictedLaw Iᶜ)[|EO]
  let μF := (restrictedLaw Iᶜ)[|FO]
  let μI := (restrictedLaw I)[|LI]
  obtain ⟨pE,pI⟩ := positive_record_masses fU sur subU subL locE mE whiteE posE
  have pF := (positive_record_masses fV sur subV subL locF mF whiteF posF).1
  let : IsProbabilityMeasure μE := cond_isProbabilityMeasure pE
  let : IsProbabilityMeasure μF := cond_isProbabilityMeasure pF
  let : IsProbabilityMeasure μI := cond_isProbabilityMeasure pI
  let Ω := (((↥(Iᶜ) → Bool) × (↥(Iᶜ) → Bool)) × (I → Bool))
  let M := (μE.prod μF).prod μI
  let sample : Ω → Config×Config := fun p =>
    (joinBits I (p.1.1,p.2),joinBits I (p.1.2,p.2))
  have mh := joinBits_measurable I
  have m₁ : Measurable (fun p : Ω => (p.1.1,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have m₂ : Measurable (fun p : Ω => (p.1.2,p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have ms : Measurable sample := (mh.comp m₁).prodMk (mh.comp m₂)
  let J := M.map sample
  let : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).mpr inferInstance
  refine ⟨J,inferInstance,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · have mp : MeasurePreserving (fun p : Ω => (p.1.1,p.2)) M (μE.prod μI) :=
      (measurePreserving_fst : MeasurePreserving Prod.fst (μE.prod μF) μE).prod
        (MeasurePreserving.id μI)
    rw [conditional_circuit_record_factor fU sur subU subL locE mE whiteE]
    change (M.map sample).map Prod.fst = (μE.prod μI).map (joinBits I)
    rw [Measure.map_map measurable_fst ms,← mp.map_eq,Measure.map_map mh m₁]
    rfl
  · have mp : MeasurePreserving (fun p : Ω => (p.1.2,p.2)) M (μF.prod μI) :=
      (measurePreserving_snd : MeasurePreserving Prod.snd (μE.prod μF) μF).prod
        (MeasurePreserving.id μI)
    rw [conditional_circuit_record_factor fV sur subV subL locF mF whiteF]
    change (M.map sample).map Prod.snd = (μF.prod μI).map (joinBits I)
    rw [Measure.map_map measurable_snd ms,← mp.map_eq,Measure.map_map mh m₂]
    rfl
  · let G : Set Ω := (EO ×ˢ FO) ×ˢ univ
    have mEO := measurableSet_outsideRecord C fU mE
    have mFO := measurableSet_outsideRecord C fV mF
    have mG : MeasurableSet G := (mEO.prod mFO).prod MeasurableSet.univ
    have gMass : M G = 1 := by
      change ((μE.prod μF).prod μI) ((EO ×ˢ FO) ×ˢ univ) = _
      rw [Measure.prod_prod,Measure.prod_prod,measure_univ,
        cond_apply_self_one _ mEO pE,cond_apply_self_one _ mFO pF,one_mul,one_mul]
    have bad : sample ⁻¹' (fixedCircuitSuccess C U V)ᶜ ⊆ Gᶜ := by
      intro x hx hx'
      refine hx ⟨?_,?_,?_⟩
      · have ho : WiredCircuit C U (joinBits I (x.1.1,fun _ => false)) := hx'.1.1.2
        exact (wiredCircuit_local C U (fun s hs =>
          by simp [sample,joinBits,show s ∉ I from hs])).mpr ho
      · have ho : WiredCircuit C V (joinBits I (x.1.2,fun _ => false)) := hx'.1.2.2
        exact (wiredCircuit_local C V (fun s hs =>
          by simp [sample,joinBits,show s ∉ I from hs])).mpr ho
      · intro s hs
        simp [sample,joinBits,show s ∈ I from hs]
    rw [show J = M.map sample from rfl, Measure.map_apply ms (measurableSet_fixedCircuitSuccess C fU fV).compl]
    exact le_antisymm ((measure_mono bad).trans_eq (by rw [measure_compl mG (by finiteness),measure_univ,gMass,tsub_self]))
      bot_le

end
end KiwiLean.R398.Arm
