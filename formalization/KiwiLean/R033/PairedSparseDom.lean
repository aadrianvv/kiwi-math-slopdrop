import KiwiLean.R033.DoubleSection
import Mathlib.MeasureTheory.Constructions.Pi
/-! Product section price for any selected subset of physically marked
blocks. Each mark may see both Brownian paths, but their joint marginal
must actually be the independent Brownian law. All unselected degrees
of freedom in the two channels are integrated, not conditioned away. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory
def pairedReads {ι Y X:Type} (u:ι→Y→X×X)(y:ι→Y):(ι→X)×(ι→X):=
  (fun i=>(u i (y i)).1,fun i=>(u i (y i)).2)

theorem pairedReads_law {ι Y X:Type}[Fintype ι][MeasurableSpace Y][MeasurableSpace X]
    (ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)](μ:ι→Measure X)[∀i,IsProbabilityMeasure (μ i)]
    (u:ι→Y→X×X)(hu:∀i,MeasurePreserving (u i) (ν i) ((μ i).prod (μ i))):
    MeasurePreserving (pairedReads u) (Measure.pi ν) ((Measure.pi μ).prod (Measure.pi μ)):=by
  exact (measurePreserving_arrowProdEquivProdArrow X X ι μ μ).comp
    (measurePreserving_pi ν (fun i=>(μ i).prod (μ i)) hu)

theorem paired_sparse_dom {ι Y X W V:Type}[Fintype ι][MeasurableSpace Y][MeasurableSpace X]
    [MeasurableSpace W][MeasurableSpace V]
    (ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)](μ:ι→Measure X)[∀i,IsProbabilityMeasure (μ i)]
    (μa:Measure W)[IsProbabilityMeasure μa](μb:Measure V)[IsProbabilityMeasure μb]
    (u:ι→Y→X×X)(hu:∀i,MeasurePreserving (u i) (ν i) ((μ i).prod (μ i)))
    {A:Set ((ι→X)×W)}(ma:MeasurableSet A){B:Set ((ι→X)×V)}(mb:MeasurableSet B)
    (wa wb:ι→X→ℝ)(h0:∀i t,0≤wa i t)
    (da:∀x,μa.real (Prod.mk x ⁻¹' A)≤((Measure.pi μ).prod μa).real A*∏i,wa i (x i))
    (db:∀x,μb.real (Prod.mk x ⁻¹' B)≤((Measure.pi μ).prod μb).real B*∏i,wb i (x i))
    (y:ι→Y):
    let C:=doubleSection (pairedReads u) A B
    (μa.prod μb).real (Prod.mk y ⁻¹' C)≤((Measure.pi ν).prod (μa.prod μb)).real C*
      ∏i,(wa i (u i (y i)).1*wb i (u i (y i)).2):=by
  let v:=pairedReads u y
  have E:=doubleSection_mass μa μb (pairedReads_law ν μ u hu) ma mb
  change (μa.prod μb).real ((Prod.mk v.1 ⁻¹' A) ×ˢ (Prod.mk v.2 ⁻¹' B))≤_
  rw [measureReal_prod_prod,E,Finset.prod_mul_distrib]
  exact (mul_le_mul (da v.1) (db v.2) measureReal_nonneg
      (mul_nonneg measureReal_nonneg (Finset.prod_nonneg (fun i _=>h0 i _)))).trans_eq (by dsimp only [v,pairedReads];ring)
#print axioms pairedReads_law
#print axioms paired_sparse_dom
end KiwiLean.R033
