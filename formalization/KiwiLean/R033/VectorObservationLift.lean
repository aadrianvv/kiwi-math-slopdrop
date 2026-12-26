import KiwiLean.R007.StatisticLift
/-! Lift arbitrary finite observations, not just a scalar, to an
entire Borel path while retaining the external coefficient marginal.
Applied to the Brownian increment vector, this preserves every
Gaussian endpoint on every cell simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem lift_vector_observations {Ω X E:Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace E] [MeasurableEq E] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (μ:Measure X) [IsProbabilityMeasure μ] (g:Ω→E) (f:X→E) (hg:Measurable g)
    (hf:Measurable f) (law:ν.map g=μ.map f):
    ∃Q:Measure (Ω×X), IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q ν ∧ MeasurePreserving Prod.snd Q μ ∧ ∀ᵐ z ∂Q,f z.2=g z.1:=by
  let K:=condDistrib id f μ
  let Q:=ν ⊗ₘ (K.comap g hg)
  let p:=fun z:Ω×X=>(g z.1,z.2)
  let b:=fun x:X=>(f x,x)
  have mp:Measurable p:=(hg.comp measurable_fst).prodMk measurable_snd
  have mb:Measurable b:=hf.prodMk measurable_id
  have H:Q.map p=μ.map b:=by
    rw [show Q.map p=(ν.map g) ⊗ₘ K from KiwiLean.R007.BlockFourier.push_pulled_kernel ν K g hg,law]
    exact compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  refine ⟨Q,by dsimp [Q,K];infer_instance, ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · exact Measure.fst_compProd _ _
  · change Q.map ((Prod.snd:E×X→X) ∘ p)=μ
    rw [←Measure.map_map measurable_snd mp,H,Measure.map_map measurable_snd mb]
    exact Measure.map_id
  · have S:MeasurableSet {z:E×X|f z.2=z.1}:=measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    apply (ae_map_iff mp.aemeasurable S).mp
    rw [H]
    exact (ae_map_iff mb.aemeasurable S).mpr (ae_of_all _ fun _=>rfl)
#print axioms lift_vector_observations
end KiwiLean.R033
