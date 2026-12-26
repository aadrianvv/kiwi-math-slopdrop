import KiwiLean.R033.GroupVectors
/-! Measurable parity interleaving preserves full iid product law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
def interleavePair (n:ℕ)(v:(Fin n→ℝ)×(Fin n→ℝ))(j:Fin (n*2)):ℝ:=
  MeasurableEquiv.finTwoArrow.symm (v.1 j.divNat,v.2 j.divNat) j.modNat

theorem interleave_iid_law (n:ℕ)(ν:Measure ℝ)[IsProbabilityMeasure ν]:
    MeasurePreserving (interleavePair n) ((Measure.pi (fun _:Fin n=>ν)).prod (Measure.pi (fun _:Fin n=>ν)))
       (Measure.pi (fun _:Fin (n*2)=>ν)):=by
  let Z:=fun (v:(Fin n→ℝ)×(Fin n→ℝ))(j:Fin n)=>(v.1 j,v.2 j)
  let Y:=fun (v:Fin n→ℝ×ℝ) (j:Fin n)=>(MeasurableEquiv.finTwoArrow.symm (v j):Fin 2→ℝ)
  have z:MeasurePreserving Z ((Measure.pi (fun _:Fin n=>ν)).prod (Measure.pi (fun _:Fin n=>ν)))
      (Measure.pi (fun _:Fin n=>ν.prod ν)):=(measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _=>ν) (fun _=>ν)).symm _
  have y:MeasurePreserving Y (Measure.pi (fun _:Fin n=>ν.prod ν)) (Measure.pi (fun _:Fin n=>Measure.pi (fun _:Fin 2=>ν))):=
    measurePreserving_pi (fun _:Fin n=>ν.prod ν) (fun _=>Measure.pi (fun _:Fin 2=>ν)) (fun _=>(measurePreserving_finTwoArrow ν).symm _)
  exact (grouped_iid_law (m:=n) (l:=2) ν).comp (y.comp z)

theorem interleave_at_pair {n:ℕ}(v:(Fin n→ℝ)×(Fin n→ℝ))(j:Fin n):
    interleavePair n v (finProdFinEquiv (j,(0:Fin 2)))=v.1 j ∧
    interleavePair n v (finProdFinEquiv (j,(1:Fin 2)))=v.2 j:=by
  constructor
  · change MeasurableEquiv.finTwoArrow.symm (v.1 (finProdFinEquiv.symm (finProdFinEquiv (j,(0:Fin 2)))).1,
          v.2 (finProdFinEquiv.symm (finProdFinEquiv (j,(0:Fin 2)))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (j,(0:Fin 2)))).2=_
    rw [Equiv.symm_apply_apply];rfl
  · change MeasurableEquiv.finTwoArrow.symm (v.1 (finProdFinEquiv.symm (finProdFinEquiv (j,(1:Fin 2)))).1,
          v.2 (finProdFinEquiv.symm (finProdFinEquiv (j,(1:Fin 2)))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (j,(1:Fin 2)))).2=_
    rw [Equiv.symm_apply_apply];rfl

#print axioms interleave_iid_law
#print axioms interleave_at_pair
end KiwiLean.R033
