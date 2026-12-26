import KiwiLean.R033.GroupVectors
/-! Product flattening with genuinely non-identical marginals,
adapted from R033's iid `GroupVectors`. The two sides of each
within-block coupling need not be independent of each other. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
theorem flatten_varying_law {ι κ E:Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (ν:ι×κ→Measure E)[∀z,IsProbabilityMeasure (ν z)]:
    MeasurePreserving (flattenGroups (ι:=ι) (κ:=κ) (E:=E))
       (Measure.pi (fun i:ι=>Measure.pi (fun j:κ=>ν (i,j)))) (Measure.pi ν):=by
  classical
  let f:=flattenGroups (ι:=ι) (κ:=κ) (E:=E)
  have mf:Measurable f:=Measurable.of_eval (fun j=>(measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
  refine ⟨mf,(Measure.pi_eq (fun s ms=>?_)).symm⟩
  rw [Measure.map_apply mf (MeasurableSet.univ_pi ms)]
  have pre:f ⁻¹' univ.pi s = univ.pi (fun i:ι=>univ.pi (fun j:κ=>s (i,j))):=by
    ext x; simp [f,flattenGroups,Set.mem_pi,Prod.forall]
  rw [pre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun j:ι×κ=>ν j (s j))).symm

theorem grouped_varying_law {E:Type*} [MeasurableSpace E] {m l:ℕ} (ν:Fin (m*l)→Measure E)[∀z,IsProbabilityMeasure (ν z)]:
    MeasurePreserving (fun z:Fin m→Fin l→E=>fun j:Fin (m*l)=>z j.divNat j.modNat)
      (Measure.pi (fun i:Fin m=>Measure.pi (fun j:Fin l=>ν (finProdFinEquiv (i,j)))))
      (Measure.pi ν):=by
  have e:((MeasurableEquiv.piCongrLeft (fun _:Fin (m*l)=>E) finProdFinEquiv) ∘ flattenGroups)=
      (fun z:Fin m→Fin l→E=>fun j:Fin (m*l)=>z j.divNat j.modNat):=by
    funext z j
    obtain ⟨ij,rfl⟩:=finProdFinEquiv.surjective j
    simp only [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    change z ij.1 ij.2=z (finProdFinEquiv.symm (finProdFinEquiv ij)).1 (finProdFinEquiv.symm (finProdFinEquiv ij)).2
    rw [Equiv.symm_apply_apply]
  rw [←e]
  exact (measurePreserving_piCongrLeft (α:=fun _:Fin (m*l)=>E) ν finProdFinEquiv).comp
    (flatten_varying_law (fun z:Fin m×Fin l=>ν (finProdFinEquiv z)))

theorem actual_blocks_flatten {E X Ω:Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Ω]
    {P:Measure Ω} [IsProbabilityMeasure P] {m l:ℕ} (L:Fin m→Measure E) [∀i,IsProbabilityMeasure (L i)]
    (Y:Fin m→Ω→E) (law:∀i,HasLaw (Y i) (L i) P) (ind:iIndepFun Y P)
    (F:Fin m→E→Fin l→X) (ν:Fin (m*l)→Measure X) [∀j,IsProbabilityMeasure (ν j)]
    (mf:∀i,MeasurePreserving (F i) (L i) (Measure.pi fun j:Fin l=>ν (finProdFinEquiv (i,j)))):
    HasLaw (fun w:Ω=>fun j:Fin (m*l)=>F j.divNat (Y j.divNat w) j.modNat) (Measure.pi ν) P:=by
  have B:=measurePreserving_pi L (fun i:Fin m=>Measure.pi (fun j:Fin l=>ν (finProdFinEquiv (i,j)))) mf
  exact ((grouped_varying_law ν).comp B).hasLaw.fun_comp (ind.hasLaw_pi law)
#print axioms actual_blocks_flatten
end KiwiLean.R007.BlockFourier
