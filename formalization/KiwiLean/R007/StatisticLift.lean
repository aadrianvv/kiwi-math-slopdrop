import Mathlib.Probability.Kernel.CondDistrib
/-! Lift a coupled real statistic to the actual input law without changing
the auxiliary coupled noise. For example, an entire coefficient vector
can be redrawn over its coupled chunk sum. This is a genuine standard
Borel disintegration, not an independence premise on the input vector. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem push_pulled_kernel {A B C:Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ν:Measure A) [SFinite ν] (K:Kernel B C) [IsSFiniteKernel K] (g:A→B) (hg:Measurable g) :
    (ν ⊗ₘ (K.comap g hg)).map (fun z:A×C=>(g z.1,z.2)) = (ν.map g) ⊗ₘ K := by
  let p:=fun z:A×C=>(g z.1,z.2)
  have mp:Measurable p:=(hg.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply mp hs,Measure.compProd_apply (mp hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

theorem lift_equal_real_statistics {Ω X:Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (μ:Measure X) [IsProbabilityMeasure μ] (g:Ω→ℝ) (f:X→ℝ) (hg:Measurable g)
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
  · change Q.map ((Prod.snd:ℝ×X→X) ∘ p)=μ
    rw [←Measure.map_map measurable_snd mp,H,Measure.map_map measurable_snd mb]
    exact Measure.map_id
  · have S:MeasurableSet {z:ℝ×X|f z.2=z.1}:=measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    apply (ae_map_iff mp.aemeasurable S).mp
    rw [H]
    exact (ae_map_iff mb.aemeasurable S).mpr (ae_of_all _ fun _=>rfl)

#print axioms lift_equal_real_statistics
end KiwiLean.R007.BlockFourier
