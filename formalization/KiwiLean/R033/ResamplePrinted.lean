import KiwiLean.R033.ThreeOrderingLaw
import KiwiLean.R033.ThreeEventRatio
/-! An iid finite Kac vector after replacing both cutoff words on wholly
fresh replicas. The middle may retain arbitrary correlations with the
reference event on its own replica. We never recondition fresh words on
an obsolete Gaussian trajectory. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Finset
open scoped ENNReal

theorem endSite_le (n H:ℕ)(i:Fin (n+1)):(endSite n H i).2≤n:=by
  have b:=i.isLt
  simp only [endSite]
  split_ifs <;> dsimp <;> omega

def finiteEndSite (n H:ℕ)(i:Fin (n+1)):Fin 3×Fin (n+1):=
  ((endSite n H i).1,⟨(endSite n H i).2,Nat.lt_succ_of_le (endSite_le n H i)⟩)

theorem finiteEndSite_inj (n H:ℕ):Function.Injective (finiteEndSite n H):=by
  intro i j h
  apply endSite_inj n H
  exact congrArg (fun p:Fin 3×Fin (n+1)=>(p.1,p.2.val)) h

def resampledEnds {X:Type*}(n H:ℕ)(P:X→Fin (n+1)→ℝ)(z:Fin 3→X)(i:Fin (n+1)):ℝ:=
  P (z (finiteEndSite n H i).1) (finiteEndSite n H i).2

theorem resampled_ends_iid {X:Type*}[MeasurableSpace X](W:Measure X)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](n H:ℕ)(P:X→Fin (n+1)→ℝ)
    (raw:MeasurePreserving P W (Measure.pi (fun _:Fin (n+1)=>ν))):
    MeasurePreserving (resampledEnds n H P) (Measure.pi (fun _:Fin 3=>W))
      (Measure.pi (fun _:Fin (n+1)=>ν)):=by
  let ρ:=Measure.pi (fun _:Fin (n+1)=>ν)
  let μ:=Measure.pi (fun _:Fin 3×Fin (n+1)=>ν)
  let p:=fun (z:Fin 3→X)(i:Fin 3)=>P (z i)
  have mp:MeasurePreserving p (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin 3=>ρ)):=
    measurePreserving_pi (fun _:Fin 3=>W) (fun _:Fin 3=>ρ) (fun _=>raw)
  let e:=MeasurableEquiv.curry (Fin 3) (Fin (n+1)) ℝ
  have me:MeasurePreserving e.symm (Measure.pi (fun _:Fin 3=>ρ)) μ:=by
    constructor
    · exact e.symm.measurable
    · simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry_symm
        (fun (_:Fin 3) (_:Fin (n+1))=>ν)
  let f:=fun (z:Fin 3×Fin (n+1)→ℝ)(i:Fin (n+1))=>z (finiteEndSite n H i)
  have mv:Measurable f:=Measurable.of_eval (fun j=>measurable_pi_apply _)
  have nd:iIndepFun (fun (j:Fin 3×Fin (n+1))(ω:Fin 3×Fin (n+1)→ℝ)=>ω j) μ:=
    iIndepFun_pi (X:=fun _ x=>x) (fun _=>aemeasurable_id)
  have joint:=(nd.precomp (g:=finiteEndSite n H) (finiteEndSite_inj n H)).hasLaw_pi
    (fun i=>(measurePreserving_eval (fun _:Fin 3×Fin (n+1)=>ν) (finiteEndSite n H i)).hasLaw)
  have MF:MeasurePreserving f μ (Measure.pi (fun _:Fin (n+1)=>ν)):=⟨mv,joint.map_eq⟩
  exact MF.comp (me.comp mp)

theorem resample_two_ends_lower {X:Type}[MeasurableSpace X](W:Measure X)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](n H:ℕ)(P:X→Fin (n+1)→ℝ)
    (raw:MeasurePreserving P W (Measure.pi (fun _:Fin (n+1)=>ν)))(A B E:Set X)
    (T:Set (Fin (n+1)→ℝ))(m:MeasurableSet T)
    (works:∀z:Fin 3→X,z 0∈A→z 1∈B→z 2∈E→ resampledEnds n H P z∈T):
    W.real A*W.real B*W.real E≤(Measure.pi (fun _:Fin (n+1)=>ν)).real T:=by
  let V:=Measure.pi fun _:Fin 3=>W
  have sub:threeConditions A B E⊆resampledEnds n H P ⁻¹' T:=
    fun z hz=>works z hz.1 hz.2.1 hz.2.2
  have pay:=measureReal_mono (μ:=V) sub
  rw [←three_event_mass W A B E]
  exact pay.trans_eq (congrArg ENNReal.toReal
    ((resampled_ends_iid W ν n H P raw).measure_preimage m.nullMeasurableSet))

#print axioms resampled_ends_iid
#print axioms resample_two_ends_lower
end KiwiLean.R033
