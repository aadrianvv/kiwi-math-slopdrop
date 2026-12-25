import KiwiLean.R033.PrefixResampling
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Identifying the actual conditional law of every accepted-refresh Gibbs
prefix. No disintegration theorem, topology or regular conditional density
is required. Positive section mass must hold only almost surely. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
def prefixSectionMass (γ:Measure X)(A:Set (X×Y))(y:Y):ℝ≥0∞:=γ ((fun x:X=>(x,y)) ⁻¹' A)

theorem weighted_prefix_law (P:Measure (X×Y))(γ:Measure X)[IsFiniteMeasure P][IsProbabilityMeasure γ]
    {A:Set (X×Y)}(ma:MeasurableSet A)(inv:(prefixUpdateKernel γ A) ∘ₘ P=P):
    P.withDensity (fun z=>prefixSectionMass γ A z.2)=(γ.prod (P.map Prod.snd)).restrict A:=by
  classical
  let σ:=P.map Prod.snd
  have ps:MeasurePreserving Prod.snd P σ:=⟨measurable_snd,rfl⟩
  have pc:MeasurePreserving (@prefixCandidate X Y) (P.prod γ) (γ.prod σ):=
    ((MeasurePreserving.id γ).prod ps).comp Measure.measurePreserving_swap
  ext S ms
  let old:=prefixCandidate ⁻¹' A∩Prod.fst ⁻¹' S
  let new:=prefixCandidate ⁻¹' (A∩S)
  have ex:(P.prod γ) old=(P.prod γ) new:=by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (P.prod γ) _) (measure_ne_top (P.prod γ) _)).mp
    exact (prefix_accept_balance P γ ma ms inv).symm
  have m:MeasurableSet old:=(prefixCandidate_meas ma).inter (measurable_fst ms)
  have D:(P.prod γ) old=(P.withDensity (fun z=>prefixSectionMass γ A z.2)) S:=by
    rw [Measure.prod_apply m,withDensity_apply _ ms,←lintegral_indicator ms]
    apply lintegral_congr; intro z
    by_cases hz:z∈S
    · rw [indicator_of_mem hz]
      apply congrArg γ; ext x; change ((x,z.2)∈A ∧ z∈S)↔(x,z.2)∈A
      simp only [hz,and_true]
    · rw [indicator_of_notMem hz]
      have E:Prod.mk z ⁻¹' old=∅:=by ext x; change ((x,z.2)∈A ∧ z∈S)↔False;simp only [hz,and_false]
      rw [E,measure_empty]
  rw [←D,ex,Measure.restrict_apply ms,inter_comm S A]
  exact pc.measure_preimage (ma.inter ms).nullMeasurableSet

/-- An invariant rare law is literally a restriction of a product with
the specified Gaussian prefix. Its compensating suffix measure can be
infinite even though the law is a probability. -/
theorem represented_prefix_law (P:Measure (X×Y))(γ:Measure X)[IsFiniteMeasure P][IsProbabilityMeasure γ]
    {A:Set (X×Y)}(ma:MeasurableSet A)(inv:(prefixUpdateKernel γ A) ∘ₘ P=P)
    (pos:∀ᵐ z ∂P,prefixSectionMass γ A z.2≠0):
    ∃σ:Measure Y,SFinite σ ∧ P=(γ.prod σ).restrict A:=by
  let a:=prefixSectionMass γ A
  have am:Measurable a:=measurable_measure_prodMk_right ma
  let σ:=(P.map Prod.snd).withDensity (fun y=>(a y)⁻¹)
  refine ⟨σ,inferInstance,?_⟩
  have ne:∀ᵐ z ∂P,a z.2≠∞:=ae_of_all _ (fun z=>measure_ne_top γ _)
  have E:((P.withDensity (fun z=>a z.2)).withDensity (fun z=>(a z.2)⁻¹))=P:=
    withDensity_inv_same (am.comp measurable_snd) pos ne
  rw [weighted_prefix_law P γ ma inv] at E
  change P=(γ.prod ((P.map Prod.snd).withDensity (fun y=>(a y)⁻¹))).restrict A
  have iden := prod_withDensity_right (μ:=γ) (ν:=P.map Prod.snd) (g:=fun y=>(a y)⁻¹) (show Measurable (fun y=>(a y)⁻¹) from am.inv)
  rw [iden,restrict_withDensity ma]
  exact E.symm
#print axioms weighted_prefix_law
#print axioms represented_prefix_law
end KiwiLean.R033
