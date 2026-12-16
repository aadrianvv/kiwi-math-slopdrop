import KiwiLean.R398.WiredAttachment
import KiwiLean.R404.TriangularOutermostReduction

/-! Literal exterior records. Given an exterior-determined selected
white circuit, conditioning on reaching the target disk factors into
an exterior wired record and an interior arm from the target to the
circuit. The inside law is independent of the exterior record and of
the original domain once the circuit is fixed.

The selector is the exact finite R404 max-and-tie selector. Its
exterior locality takes the previously isolated envelope hypothesis;
the product identity itself works for any exterior-local record. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal
noncomputable section

def insideReach (I : Set Site) (L : ℝ) : Set Config :=
  {ω | ∃ x ∈ disk L, x ∈ I ∧
    ∃ t ∈ I, Walk (openSites ω ∩ I) x t ∧ ∃ q ∉ I, adjacent t q}

theorem insideReach_local (I : Set Site) (L : ℝ) : SiteLocal I (insideReach I L) := by
  intro ω ν he
  have hh : openSites ω ∩ I = openSites ν ∩ I := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  change (∃ x ∈ disk L, x ∈ I ∧ ∃ t ∈ I, Walk (openSites ω ∩ I) x t ∧
    ∃ q ∉ I, adjacent t q) ↔ _
  rw [hh]
  rfl

theorem reach_iff_insideReach {I U : Set Site} {ω : Config} (H : Shield I U ω)
    {L : ℝ} (hL : disk L ⊆ I) :
    ω ∈ reach U L ↔ ω ∈ insideReach I L := by
  constructor
  · rintro ⟨x,hx,hd⟩
    exact ⟨x,hd,hL hd,(H.wire (hL hd)).mp hx⟩
  · rintro ⟨x,hd,hi,hx⟩
    exact ⟨x,(H.wire hi).mpr hx,hd⟩

theorem wiredCircuit_of_reach {C : LatticeCycle} {U : Set Site} {L : ℝ} {ω : Config}
    (sur : C.Surrounds 0) (subU : C.inside 0 ⊆ U) (white : C.vertices ⊆ openSites ω)
    (subL : disk L ⊆ C.inside 0) (h : ω ∈ reach U L) : WiredCircuit C U ω := by
  obtain ⟨x,⟨a,ha,w⟩,hx⟩ := h
  obtain ⟨y,hy,wy⟩ := walk_hits_circuit (walk_reverse w) (subL hx) (fun h => ha (subU h))
  exact ⟨sur,subU,white,y,hy,wired_append ⟨a,ha,w⟩ wy⟩

theorem reach_iff_wiredCircuit_insideReach {C : LatticeCycle} {U : Set Site} {L : ℝ} {ω : Config}
    (sur : C.Surrounds 0) (subU : C.inside 0 ⊆ U) (white : C.vertices ⊆ openSites ω)
    (subL : disk L ⊆ C.inside 0) :
    ω ∈ reach U L ↔ WiredCircuit C U ω ∧ ω ∈ insideReach (C.inside 0) L := by
  constructor
  · intro h
    have hc := wiredCircuit_of_reach sur subU white subL h
    exact ⟨hc,(reach_iff_insideReach hc.shield subL).mp h⟩
  · exact fun h => (reach_iff_insideReach h.1.shield subL).mpr h.2

theorem selectedCircuit_local {t : ℕ} (H : AnnularCandidate.ExteriorEnvelope (0:Site) t)
    (C : AnnularCandidate (0:Site) t) :
    SiteLocal C.insideᶜ {ω | AnnularCandidate.select 0 t ω = some C} := by
  intro ω ν same
  have transfer {α β : Config} (h : Set.EqOn α β C.insideᶜ)
      (hs : AnnularCandidate.select 0 t α = some C) :
      AnnularCandidate.select 0 t β = some C := by
    rw [← hs]
    apply AnnularCandidate.select_stable_of_exteriorEnvelope H
    intro x hx
    rw [hs] at hx
    exact h hx.2
  exact ⟨transfer (fun x hx => same x hx),transfer (fun x hx => (same x hx).symm)⟩

theorem wiredCircuit_local (C : LatticeCycle) (U : Set Site) :
    SiteLocal (C.inside 0)ᶜ {ω | WiredCircuit C U ω} := by
  intro ω ν he
  have transfer {α β : Config} (h : Set.EqOn α β (C.inside 0)ᶜ)
      (hc : WiredCircuit C U α) : WiredCircuit C U β := by
    have hh := hc.refresh_inside (A := C.inside 0) Subset.rfl β
    have hβ : refresh (C.inside 0) α β = β := by
      funext x
      by_cases hx : x ∈ C.inside 0
      · exact refresh_in hx _ _
      · rw [refresh_out hx]
        exact h hx
    rwa [hβ] at hh
  exact ⟨transfer (fun x hx => he x hx),transfer (fun x hx => (he x hx).symm)⟩

theorem measurableSet_wiredCircuit (C : LatticeCycle) {U : Set Site} (hU : U.Finite) :
    MeasurableSet {ω | WiredCircuit C U ω} := by
  apply SiteLocal.measurableSet (A := C.vertices ∪ U) _ ((finite_range _).union hU)
  intro ω ν he
  have transfer {α β : Config} (h : ∀ s ∈ C.vertices ∪ U, α s = β s)
      (hc : WiredCircuit C U α) : WiredCircuit C U β := by
    obtain ⟨sur,subU,openC,x,hx,hxw⟩ := hc
    exact ⟨sur,subU,fun s hs => (h s (Or.inl hs)).symm.trans (openC hs),x,hx,
      (wired_local (fun s hs => h s (Or.inr hs))) ▸ hxw⟩
  exact ⟨transfer he,transfer (fun x hx => (he x hx).symm)⟩

def restrictedLaw (A : Set Site) : Measure (A → Bool) :=
  Measure.infinitePi (fun _ : A => bernoulliMeasure true false critical)

instance (A : Set Site) : IsProbabilityMeasure (restrictedLaw A) := by unfold restrictedLaw; infer_instance

private theorem projectLaw (A : Set Site) :
    (siteLaw critical).map (project A) = restrictedLaw A := Measure.infinitePi_map_restrict' _

theorem split_preserves (I : Set Site) :
    MeasurePreserving (fun ω : Config => (project Iᶜ ω,project I ω)) (siteLaw critical)
      ((restrictedLaw Iᶜ).prod (restrictedLaw I)) := by
  have hind : iIndepFun (fun (x : Site) (ω : Config) => ω x) (siteLaw critical) :=
    iIndepFun_infinitePi (P := fun _ : Site => bernoulliMeasure true false critical)
      (X := fun _ => id) (fun _ => measurable_id)
  have pair : IndepFun (project Iᶜ) (project I) (siteLaw critical) :=
    iIndepFun.indepFun_set Iᶜ I disjoint_compl_left hind (fun z => measurable_pi_apply z)
  have h₁ := project_measurable Iᶜ
  have h₂ := project_measurable I
  exact ⟨h₁.prodMk h₂,by rw [pair.map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable,projectLaw,projectLaw]⟩

theorem join_preserves (I : Set Site) :
    MeasurePreserving (joinBits I) ((restrictedLaw Iᶜ).prod (restrictedLaw I)) (siteLaw critical) := by
  have split := split_preserves I
  have hjoin := joinBits_measurable I
  refine ⟨hjoin,?_⟩
  have he : joinBits I ∘ (fun ω : Config => (project Iᶜ ω,project I ω)) = id := by
    funext ω s
    by_cases h : s ∈ I <;> simp [joinBits,project,h]
  rw [← split.map_eq,Measure.map_map hjoin split.measurable,he,Measure.map_id]

def outsideRecord (C : LatticeCycle) (U : Set Site) (E : Set Config) :
    Set (↥((C.inside 0)ᶜ) → Bool) :=
  {g | let ω := joinBits (C.inside 0) (g,fun _ => false)
       ω ∈ E ∧ WiredCircuit C U ω}

def insideRecord (I : Set Site) (L : ℝ) : Set (I → Bool) :=
  {g | joinBits I ((fun _ => false),g) ∈ insideReach I L}

theorem measurableSet_outsideRecord (C : LatticeCycle) {U : Set Site} (fU : U.Finite)
    {E : Set Config} (hE : MeasurableSet E) : MeasurableSet (outsideRecord C U E) := by
  exact (hE.inter (measurableSet_wiredCircuit C fU)).preimage
    ((joinBits_measurable (C.inside 0)).comp (measurable_id.prodMk measurable_const))

theorem measurableSet_insideRecord {I : Set Site} (fI : I.Finite) (L : ℝ) :
    MeasurableSet (insideRecord I L) :=
  ((insideReach_local I L).measurableSet fI).preimage
    ((joinBits_measurable I).comp (measurable_const.prodMk measurable_id))

theorem join_preimage_circuit_record {C : LatticeCycle} {U : Set Site} {L : ℝ} {E : Set Config}
    (sur : C.Surrounds 0) (subU : C.inside 0 ⊆ U) (subL : disk L ⊆ C.inside 0)
    (loc : SiteLocal (C.inside 0)ᶜ E) (white : ∀ ω ∈ E, C.vertices ⊆ openSites ω) :
    joinBits (C.inside 0) ⁻¹' (reach U L ∩ E) =
      outsideRecord C U E ×ˢ insideRecord (C.inside 0) L := by
  ext g
  let I := C.inside 0
  let ω := joinBits I g
  let ωo := joinBits I (g.1,fun _ => false)
  let ωi := joinBits I ((fun _ => false),g.2)
  have outSame : ∀ s ∈ Iᶜ, ω s = ωo s := by intro s hs; simp [ω,ωo,joinBits,show s ∉ I from hs]
  have inSame : ∀ s ∈ I, ω s = ωi s := by intro s hs; simp [ω,ωi,joinBits,hs]
  have eOut : ω ∈ E ↔ ωo ∈ E := loc outSame
  have eW : WiredCircuit C U ω ↔ WiredCircuit C U ωo := wiredCircuit_local C U outSame
  have eIn : ω ∈ insideReach I L ↔ ωi ∈ insideReach I L := insideReach_local I L inSame
  change (ω ∈ reach U L ∧ ω ∈ E) ↔ ((ωo ∈ E ∧ WiredCircuit C U ωo) ∧ ωi ∈ insideReach I L)
  rw [← eOut,← eW,← eIn]
  constructor
  · rintro ⟨hr,he⟩
    obtain ⟨hw,hi⟩ := (reach_iff_wiredCircuit_insideReach sur subU (white ω he) subL).mp hr
    exact ⟨⟨he,hw⟩,hi⟩
  · rintro ⟨⟨he,hw⟩,hi⟩
    exact ⟨(reach_iff_insideReach hw.shield subL).mpr hi,he⟩

private theorem cond_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set X) (F : Set Y) :
    (μ.prod ν)[|E ×ˢ F] = (μ[|E]).prod (ν[|F]) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_restrict,
    Measure.prod_prod,ENNReal.mul_inv (Or.inr (measure_ne_top ν F)) (Or.inl (measure_ne_top μ E))]

/-- Exact factorization of both conditional marginals given a record.
In particular the normalized inside measure is independent of U and
E once the selected lattice circuit is fixed. -/
theorem conditional_circuit_record_factor {C : LatticeCycle} {U : Set Site} {L : ℝ} {E : Set Config}
    (fU : U.Finite) (sur : C.Surrounds 0) (subU : C.inside 0 ⊆ U) (subL : disk L ⊆ C.inside 0)
    (loc : SiteLocal (C.inside 0)ᶜ E) (mE : MeasurableSet E)
    (white : ∀ ω ∈ E, C.vertices ⊆ openSites ω) :
    (reachLaw U L)[|E] = Measure.map (joinBits (C.inside 0))
      (((restrictedLaw (C.inside 0)ᶜ)[|outsideRecord C U E]).prod
        ((restrictedLaw (C.inside 0))[|insideRecord (C.inside 0) L])) := by
  have mA := reach_measurable fU L
  let I := C.inside 0
  have mp := join_preserves I
  have he := join_preimage_circuit_record sur subU subL loc white
  rw [reachLaw,cond_cond_eq_cond_inter mA mE,← cond_prod,← he]
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ mp.measurable.aemeasurable,← Measure.restrict_map mp.measurable (mA.inter mE),
    ← Measure.map_apply mp.measurable (mA.inter mE), mp.map_eq]

end
end KiwiLean.R398.Arm
