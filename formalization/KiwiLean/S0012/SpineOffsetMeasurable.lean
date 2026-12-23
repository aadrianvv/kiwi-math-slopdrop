import KiwiLean.S0012.SpineOffsetRate
import KiwiLean.S0012.SpineHighVisitMeasurable

namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem measurable_offsetCount (D : Set Tree) (hD : MeasurableSet D)
    (n s j : ℕ) (v : Address) : Measurable (fun T => (offsetCount D n s j T v:ℝ)) := by
  have E (T : Tree) : (offsetCount D n s j T v:ℝ)=
      ∑ l∈Finset.range j,if below T (v.take (s+(l+1)*n))∈D then (0:ℝ) else 1 := by
    rw [offsetCount_indices,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro l hl
    split <;> simp
  rw [show (fun T=>(offsetCount D n s j T v:ℝ))=(fun T=>∑ l∈Finset.range j,if below T (v.take (s+(l+1)*n))∈D then (0:ℝ) else 1) from funext E]
  exact Finset.measurable_sum _ fun l _=>measurable_const.ite ((measurable_below _).measurableSet_preimage hD) measurable_const

theorem measurable_offsetAvoidMass (w : Tree→ℝ) (hw : Measurable w)
    (m : ℝ) (D : Set Tree) (hD : MeasurableSet D) (n s j : ℕ) (a : ℝ) :
    Measurable (offsetAvoidMass w m D n s j a) := by
  let k:=s+j*n
  let E (v : Address) (T : Tree) : Prop := (offsetCount D n s j T v:ℝ)≤a*(j:ℝ)
  let F (A : Finset Address) (T : Tree) := ∑ v∈A,if E v T then spinePathMass w (ENNReal.ofReal m) T v else 0
  have hF (A : Finset Address) : Measurable (F A) :=
    Finset.measurable_sum _ fun v _=>(measurable_spinePathMass w hw _ v).ite
      (measurableSet_le (measurable_offsetCount D hD n s j v) measurable_const) measurable_const
  have e (T : Tree) : offsetAvoidMass w m D n s j a T=F (level T k) T := by
    unfold offsetAvoidMass F; rw [Finset.sum_filter]
  intro S hS
  have eq : offsetAvoidMass w m D n s j a ⁻¹' S=⋃ A : Finset Address,{T|level T k=A}∩{T|F A T∈S} := by
    ext T
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,e]
    exact ⟨fun h=>⟨level T k,rfl,h⟩,fun ⟨A,hA,hF⟩=>hA.symm ▸ hF⟩
  rw [eq]
  exact MeasurableSet.iUnion fun A=>(measurableSet_level_eq k A).inter (hF A hS)

#print axioms measurable_offsetAvoidMass
end
end KiwiLean.S0012
