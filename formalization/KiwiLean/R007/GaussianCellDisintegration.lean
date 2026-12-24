import KiwiLean.R007.StatisticLift
/-! Preserve an entire original marked Gaussian space and match every
one of finitely many cells simultaneously. Only the finite-dimensional
coupling space being resampled must be standard Borel; the original
white-noise space, carrying auxiliary endpoint marks, need not be. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem lift_equal_observables {S Ω X:Type*} [MeasurableSpace S] [MeasurableEq S] [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (μ:Measure X) [IsProbabilityMeasure μ] (g:Ω→S) (f:X→S) (hg:Measurable g)
    (hf:Measurable f) (law:ν.map g=μ.map f) :
    ∃Q:Measure (Ω×X), IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q ν ∧ MeasurePreserving Prod.snd Q μ ∧
      ∀ᵐ z ∂Q,f z.2=g z.1 := by
  let K:=condDistrib id f μ
  let Q:=ν ⊗ₘ (K.comap g hg)
  let p:=fun z:Ω×X=>(g z.1,z.2)
  let b:=fun x:X=>(f x,x)
  have mp:Measurable p:=(hg.comp measurable_fst).prodMk measurable_snd
  have mb:Measurable b:=hf.prodMk measurable_id
  have H:Q.map p = μ.map b:=by
    rw [show Q.map p=(ν.map g) ⊗ₘ K from push_pulled_kernel ν K g hg,law]
    exact compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  refine ⟨Q,by dsimp [Q,K];infer_instance, ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · exact Measure.fst_compProd _ _
  · change Q.map ((Prod.snd:(S)×X→X) ∘ p)=μ
    rw [←Measure.map_map measurable_snd mp,H,Measure.map_map measurable_snd mb]
    exact Measure.map_id
  · have HS:MeasurableSet {z:(S)×X|f z.2=z.1}:=measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    apply (ae_map_iff mp.aemeasurable HS).mp
    rw [H]
    exact (ae_map_iff mb.aemeasurable HS).mpr (ae_of_all _ fun _=>rfl)

theorem lift_equal_cell_vectors {d:ℕ} {Ω X:Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (μ:Measure X) [IsProbabilityMeasure μ] (g:Ω→Fin d→ℝ) (f:X→Fin d→ℝ) (hg:Measurable g)
    (hf:Measurable f) (law:ν.map g=μ.map f) :
    ∃Q:Measure (Ω×X), IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q ν ∧ MeasurePreserving Prod.snd Q μ ∧
      ∀ᵐ z ∂Q,f z.2=g z.1 :=
  lift_equal_observables ν μ g f hg hf law

#print axioms lift_equal_cell_vectors
end KiwiLean.R007.BlockFourier
