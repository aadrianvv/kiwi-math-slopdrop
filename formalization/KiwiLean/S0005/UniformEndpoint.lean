import KiwiLean.S0005.ConeDecoder
import KiwiLean.S0005.Uniform

/-! # The angular occupation law determines the endpoint and terminal direction -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Ends TopologicalSpace
set_option autoImplicit false

universe u

theorem Ends.canonical_unique {ν ρ : Measure PathSpace} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (h : Brownian ν readPath) (k : Brownian ρ readPath) :
    ν = ρ := by
  let F : PathSpace → ℕ → ℂ := fun w n => w (denseSeq unitInterval n)
  have m : Measurable F := Measurable.of_eval fun n =>
    (show Continuous (fun w : PathSpace => w (denseSeq unitInterval n)) by fun_prop).measurable
  have inj : Function.Injective F := by
    intro w v eq
    ext t : 1
    exact (denseRange_denseSeq unitInterval).induction_on (p:=fun x => w x = v x)
      t (isClosed_eq w.continuous v.continuous) (fun n => congrFun eq n)
  apply (m.measurableEmbedding inj).map_injective
  let g : (ℝ → ℂ) → ℕ → ℂ := fun z n => z (denseSeq unitInterval n)
  have mg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have e : F = g ∘ history readPath 1 := by
    funext w n
    let x := denseSeq unitInterval n
    change w x = readPath (max 0 (min 1 (x:ℝ))) w
    simp only [min_eq_right x.2.2,max_eq_right x.2.1,readPath,projIcc_val]
  rw [e,← Measure.map_map mg (h.history_meas 1),← Measure.map_map mg (k.history_meas 1),
    h.path_law_unique k]

theorem uniform_endpoint :
    ∃ E : AngularLaw → ℂ, @Measurable _ _ (borel AngularLaw) _ E ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {W : ℝ → Ω → ℂ}, Brownian μ W →
          ∀ᵐ ω ∂μ, E (angular (fun s => W s ω)) = W 1 ω := by
  by_cases ex : ∃ ν : Measure PathSpace, IsProbabilityMeasure ν ∧ Brownian ν readPath
  · obtain ⟨ν,_,k⟩ := ex
    obtain ⟨D,mD,eD⟩ := trace_endpoint k
    obtain ⟨T,mT,eT⟩ := uniform_trace.{u}
    let : MeasurableSpace Trace := borel Trace
    have : BorelSpace Trace := ⟨rfl⟩
    refine ⟨D ∘ T,mD.comp mT,?_⟩
    intro Ω _ μ _ W h
    obtain ⟨w,m,version⟩ := h.path_version
    have : IsProbabilityMeasure (μ.map w) := ⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩
    rw [← canonical_unique (read_brownian h m version) k] at eD
    have y : ∀ᵐ ω ∂μ, D (imagePath (w ω)) = w ω 1 := by
      exact (ae_map_iff m.aemeasurable (measurableSet_eq_fun (mD.comp imagePath_cont.measurable)
        ((show Continuous (fun f : PathSpace => f 1) by fun_prop).measurable))).mp eD
    filter_upwards [version,eT h,y] with ω v t a
    have eq : T (angular (fun s => W s ω)) = imagePath (w ω) := by
      apply SetLike.coe_injective
      rw [t]
      change _ = range (w ω)
      ext z
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨⟨s,hs⟩,v _⟩
      rintro ⟨s,rfl⟩
      exact ⟨s,s.property,(v s).symm⟩
    rw [Function.comp_apply,eq,a,v]
    rfl
  refine ⟨fun _ => 0,measurable_const,?_⟩
  intro Ω _ μ _ W h
  obtain ⟨w,m,version⟩ := h.path_version
  exact (ex ⟨μ.map w,⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩,
    read_brownian h m version⟩).elim

theorem uniform_terminal_direction :
    ∃ E : AngularLaw → Circle, @Measurable _ _ (borel AngularLaw) _ E ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {W : ℝ → Ω → ℂ}, Brownian μ W →
          ∀ᵐ ω ∂μ, E (angular (fun s => W s ω)) = phase (W 1 ω) := by
  obtain ⟨D,m,d⟩ := uniform_endpoint.{u}
  refine ⟨phase ∘ D,phase_measurable.comp m,?_⟩
  intro Ω _ μ _ W h
  exact (d h).mono fun _ e => congrArg phase e

#print axioms uniform_endpoint
#print axioms uniform_terminal_direction
end KiwiLean.S0005
