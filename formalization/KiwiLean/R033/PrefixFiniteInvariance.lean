import KiwiLean.R033.PrefixResampling
/-! Genuine finite-volume prefix exchange. The reference law is the
actual product noise restricted to its survival event. No assumptions
are made on sections with zero survival probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
def prefixSwap (v:(X×Y)×X):(X×Y)×X:=((v.2,v.1.2),v.1.1)

theorem prefixSwap_law (γ:Measure X)(σ:Measure Y)[IsProbabilityMeasure γ][IsFiniteMeasure σ]:
    MeasurePreserving (prefixSwap (X:=X) (Y:=Y)) ((γ.prod σ).prod γ) ((γ.prod σ).prod γ):=by
  let a:=measurePreserving_prodAssoc γ σ γ
  let b:MeasurePreserving (fun z:X×(Y×X)=>(z.1,(z.2.2,z.2.1))) (γ.prod (σ.prod γ)) (γ.prod (γ.prod σ)):=
    (MeasurePreserving.id γ).prod Measure.measurePreserving_swap
  exact Measure.measurePreserving_swap.comp (b.comp a)

theorem finite_prefix_invariant (γ:Measure X)(σ:Measure Y)[IsProbabilityMeasure γ][IsFiniteMeasure σ]
    (A:Set (X×Y))(ma:MeasurableSet A):
    (prefixUpdateKernel γ A) ∘ₘ ((γ.prod σ).restrict A)=(γ.prod σ).restrict A:=by
  classical
  let μ:=γ.prod σ
  let P:=μ.restrict A
  let Q:=μ.prod γ
  let old : Set ((X×Y)×X) := Prod.fst ⁻¹' A
  let new : Set ((X×Y)×X) := prefixCandidate ⁻¹' A
  have mo:MeasurableSet old:=measurable_fst ma
  have mn:MeasurableSet new:=prefixCandidate_meas ma
  have dom:P.prod γ=Q.restrict old:=by
    change (μ.restrict A).prod γ=_
    rw [Measure.restrict_prod_eq_prod_univ]
    congr 1;ext z;simp [old]
  change (prefixUpdateKernel γ A) ∘ₘ P=P
  rw [prefixKernel_realization P γ ma]
  ext S ms
  rw [Measure.map_apply (prefixUpdate_meas ma) ms]
  have same:(P.prod γ) (Prod.fst ⁻¹' S)=P S:=
    (measurePreserving_fst (μ:=P) (ν:=γ)).measure_preimage ms.nullMeasurableSet
  rw [←same,dom,Measure.restrict_apply ((prefixUpdate_meas ma) ms),Measure.restrict_apply (measurable_fst ms)]
  let J:=old∩new∩prefixCandidate ⁻¹' S
  let K:=old∩new∩Prod.fst ⁻¹' S
  let H:=old∩newᶜ∩Prod.fst ⁻¹' S
  have mJ:MeasurableSet J:=(mo.inter mn).inter (prefixCandidate_meas ms)
  have mH:MeasurableSet H:=(mo.inter mn.compl).inter (measurable_fst ms)
  have xchg:prefixSwap ⁻¹' J=K:=by
    ext z;change ((z.2,z.1.2)∈A ∧ z.1∈A) ∧ z.1∈S ↔ _ 
    change _ ↔ (z.1∈A ∧ (z.2,z.1.2)∈A) ∧ z.1∈S
    tauto
  have hK:Q K=Q J:=xchg ▸ (prefixSwap_law γ σ).measure_preimage mJ.nullMeasurableSet
  have dJ:Disjoint J H:=Set.disjoint_left.mpr (fun z j h=>h.1.2 j.1.2)
  have dK:Disjoint K H:=Set.disjoint_left.mpr (fun z k h=>h.1.2 k.1.2)
  have eq1:(prefixUpdate A ⁻¹' S)∩old=J∪H:=by
    ext z;by_cases g:prefixCandidate z∈A <;>simp [prefixUpdate,g,old,new,J,H,and_comm]
  have eq2:(Prod.fst ⁻¹' S)∩old=K∪H:=by
    ext z;by_cases g:prefixCandidate z∈A <;>simp [g,old,new,K,H,and_comm]
  rw [eq1,eq2,measure_union dJ mH,measure_union dK mH,hK]
#print axioms finite_prefix_invariant
end KiwiLean.R033
