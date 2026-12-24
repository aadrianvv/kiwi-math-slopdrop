import KiwiLean.R404.Dec23GPSMultiTimeClocks
import Mathlib.MeasureTheory.Constructions.Pi

/-! A single finite signed space–time Poisson cloud codes *both* independent
first-clock families, including all observation times. This is proved for
the actual sampler by applying its finite first-arrival law on a disjoint
sum of the retained sites, not by assuming an independent marking theorem. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular.GPSMarks
variable {I J Z:Type*} [Fintype I] [Fintype J] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z]

def taggedSites (z:I→Z):I⊕I→Z×Bool:=Sum.elim (fun i=>(z i,true)) (fun i=>(z i,false))
omit [Fintype I] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z] in
theorem tagged_injective {z:I→Z} (h:Injective z):Injective (taggedSites z):=by
  rintro (a|a) (b|b) H
  · exact congrArg Sum.inl (h (congrArg Prod.fst H))
  · exact Bool.noConfusion (congrArg Prod.snd H)
  · exact Bool.noConfusion (congrArg Prod.snd H)
  · exact congrArg Sum.inr (h (congrArg Prod.fst H))

def splitFlags (g:(I⊕I)×J→Bool):((I×J)→Bool)×((I×J)→Bool):=
  (fun ij=>g (Sum.inl ij.1,ij.2),fun ij=>g (Sum.inr ij.1,ij.2))

theorem pooled_clock_flags (a:ℝ≥0) {z:I→Z} (inj:Injective z) (τ:J→Bias):
    let G:=allAt (arrived (taggedSites z)) τ
    let H:=allAt (arrived z) τ
    let μ:=actualCloud (timed (spatial a z))
    (actualCloud (timed (spatial a (taggedSites z)))).map (splitFlags ∘ G)=(μ.prod μ).map (Prod.map H H) :=by
  intro G H μ
  let ν:=actualCloud (timed (spatial a (taggedSites z)))
  let V:=Measure.pi fun _:I=>(volume:Measure Bias)
  let W:=Measure.pi fun _:I⊕I=>(volume:Measure Bias)
  let F:=allAt (turned (I:=I) a) τ
  let T:=allAt (turned (I:=I⊕I) a) τ
  let E:=MeasurableEquiv.sumPiEquivProdPi (fun _:I⊕I=>Bias)
  have fair:MeasurePreserving E W (V.prod V):=measurePreserving_sumPiEquivProdPi (fun _:I⊕I=>(volume:Measure Bias))
  have mg:Measurable G:=Measurable.of_eval (fun ij=>(measurable_pi_apply ij.1).comp (occupancy_meas (siteCell _ _) (siteCell_meas _ _)))
  have mh:Measurable H:=Measurable.of_eval (fun ij=>(measurable_pi_apply ij.1).comp (occupancy_meas (siteCell _ _) (siteCell_meas _ _)))
  have mt:Measurable T:=Measurable.of_eval (fun ij=>(measurable_threshold _).comp (measurable_pi_apply ij.1))
  have mf:Measurable F:=Measurable.of_eval (fun ij=>(measurable_threshold _).comp (measurable_pi_apply ij.1))
  have sg:Measurable (splitFlags (I:=I) (J:=J)):=measurable_of_countable _
  have both:ν.map G=W.map T:=first_arrival_law a (tagged_injective inj) τ
  have one:μ.map H=V.map F:=first_arrival_law a inj τ
  calc ν.map (splitFlags ∘ G)=(ν.map G).map splitFlags:=(Measure.map_map sg mg).symm
       _=(W.map T).map splitFlags:=by rw [both]
       _=W.map (splitFlags ∘ T):=Measure.map_map sg mt
       _=W.map (Prod.map F F ∘ E):=rfl
       _=(V.prod V).map (Prod.map F F):=by rw [←Measure.map_map (mf.prodMap mf) E.measurable,fair.map_eq]
       _=(μ.prod μ).map (Prod.map H H):=by rw [←Measure.map_prod_map V V mf mf,←Measure.map_prod_map μ μ mh mh,one]

def signedSpatial (m:FiniteMeasure Z):FiniteMeasure (Z×Bool):=
  m.map (fun x=>(x,true))+m.map (fun x=>(x,false))

omit [MeasurableSingletonClass Z] [Nonempty Z] in
theorem signed_spatial_atoms (a:ℝ≥0) (z:I→Z) : spatial a (taggedSites z)=signedSpatial (spatial a z):=by
  have step (b:Bool): (spatial a z).map (fun x=>(x,b))=a • ∑i, GPSBump.atom (z i,b):=by
    let L:=FiniteMeasure.mapHom (show Measurable (fun x:Z=>(x,b)) from measurable_id.prodMk measurable_const)
    change L (a • ∑i,GPSBump.atom (z i))=_
    rw [map_smul,map_sum];congr 1
    apply Finset.sum_congr rfl;intro i _
    apply Subtype.ext;exact Measure.map_dirac' (measurable_id.prodMk measurable_const) _
  rw [signedSpatial,step,step,spatial,Fintype.sum_sum_type,smul_add];rfl

omit [MeasurableSingletonClass Z] [Nonempty Z] in
theorem continuous_signedSpatial [TopologicalSpace Z] [SecondCountableTopology Z] [BorelSpace Z]:
    Continuous (signedSpatial (Z:=Z)):=
  (FiniteMeasure.continuous_map (continuous_id.prodMk continuous_const)).add
    (FiniteMeasure.continuous_map (continuous_id.prodMk continuous_const))

#print axioms pooled_clock_flags
#print axioms signed_spatial_atoms
#print axioms continuous_signedSpatial
end KiwiLean.R404.GPSPoisson
