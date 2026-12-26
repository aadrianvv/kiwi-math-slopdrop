import KiwiLean.R007.GaussianCellDisintegration
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.HasLaw
/-! Genuine local, reusable sampling rules. Besides preserving the
Gaussian cells and every external mark, every block is now a Borel
function of its own observation and ONE fresh independent uniform.
The same rule works for any ambient Gaussian realization, not just
some existential joint law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem uniform_realises_kernel {S X:Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ:Measure S) [SFinite μ] (K:Kernel S X) [IsMarkovKernel K]
    (f:S→unitInterval→X)(mf:Measurable (Function.uncurry f))
    (point:∀s,(volume:Measure unitInterval).map (f s)=K s):
    (μ.prod (volume:Measure unitInterval)).map (fun p:S×unitInterval=>(p.1,f p.1 p.2))=μ ⊗ₘ K:=by
  let F:=fun p:S×unitInterval=>(p.1,f p.1 p.2)
  have mF:Measurable F:=measurable_fst.prodMk mf
  ext s hs
  rw [Measure.map_apply mF hs,Measure.prod_apply (mF hs),Measure.compProd_apply hs]
  apply lintegral_congr_ae;filter_upwards with a
  have mp:Measurable (f a):=mf.comp (measurable_prodMk_left (x:=a))
  rw [←point a,Measure.map_apply mp (measurable_prodMk_left hs)]
  rfl

theorem sample_given_statistic {S X:Type*} [MeasurableSpace S] [MeasurableEq S]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ:Measure X) [IsProbabilityMeasure μ] (f:X→S)(mf:Measurable f):
    ∃sample:S→unitInterval→X,Measurable (Function.uncurry sample) ∧
      ∀{Ω:Type*} [MeasurableSpace Ω] (P:Measure Ω)[IsProbabilityMeasure P]
       (g:Ω→S)(_hg:MeasurePreserving g P (μ.map f)),
       MeasurePreserving (fun z:Ω×unitInterval=>sample (g z.1) z.2) (P.prod volume) μ ∧
       ∀ᵐz ∂P.prod (volume:Measure unitInterval), f (sample (g z.1) z.2)=g z.1:=by
  let K:=condDistrib id f μ
  obtain ⟨sample,ms,pk⟩:=K.exists_measurable_map_eq_unitInterval
  refine ⟨sample,ms,?_⟩
  intro Ω _ P _ g hg
  let F:=fun z:S×unitInterval=>(z.1,sample z.1 z.2)
  let liftMap:=Prod.map g (id:unitInterval→unitInterval)
  let B:=fun x:X=>(f x,x)
  have mB:Measurable B:=mf.prodMk measurable_id
  have inputMap:MeasurePreserving liftMap (P.prod volume) ((μ.map f).prod volume):=hg.prod (MeasurePreserving.id volume)
  have jointMap:MeasurePreserving (F ∘ liftMap) (P.prod volume) (μ.map B):=by
    apply MeasurePreserving.comp _ inputMap
    refine ⟨measurable_fst.prodMk ms,?_⟩
    rw [show ((μ.map f).prod volume).map F=(μ.map f) ⊗ₘ K from uniform_realises_kernel (μ.map f) K sample ms pk]
    exact compProd_map_condDistrib mf.aemeasurable measurable_id.aemeasurable
  have second:MeasurePreserving Prod.snd (μ.map B) μ:=by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_map measurable_snd mB];exact Measure.map_id
  refine ⟨second.comp jointMap,?_⟩
  let E:Set (S×X):={z|f z.2=z.1}
  have me:MeasurableSet E:=measurableSet_eq_fun (mf.comp measurable_snd) measurable_fst
  exact jointMap.quasiMeasurePreserving.tendsto_ae.eventually (show ∀ᵐz ∂μ.map B, z∈E from
    (ae_map_iff mB.aemeasurable me).mpr (ae_of_all _ (fun _=>rfl)))

/-- Independent marked local inputs give independent decoded blocks;
each joint observation/decoder equality remains simultaneous a.s. -/
theorem independent_local_samples {I Ω:Type*} [Fintype I] [MeasurableSpace Ω] {P:Measure Ω}
    {S X:I→Type*} [∀i,MeasurableSpace (S i)] [∀i,MeasurableSpace (X i)]
    (Y:∀i,Ω→S i×unitInterval) (ind:iIndepFun Y P)
    (sample:∀i,S i→unitInterval→X i)(meas:∀i,Measurable (Function.uncurry (sample i)))
    (μ:∀i,Measure (X i))(price:∀i,HasLaw (fun w=>sample i (Y i w).1 (Y i w).2) (μ i) P):
    HasLaw (fun w i=>sample i (Y i w).1 (Y i w).2) (Measure.pi μ) P:=by
  exact (ind.comp (fun i=>Function.uncurry (sample i)) meas).hasLaw_pi price

#print axioms sample_given_statistic
#print axioms independent_local_samples
end KiwiLean.R007.BlockFourier
