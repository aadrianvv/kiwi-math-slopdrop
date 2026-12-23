import KiwiLean.S0012.NormalizedUniform
import KiwiLean.S0012.FlowConsistency
import KiwiLean.S0012.SpineSmoothingDepth
import KiwiLean.S0012.PopulationPowerActual

/-! The exact normalized population law and actual limit-uniform Borel
measure supply all spine hypotheses; no arbitrary reference flow oracle. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem limitUniform_consistency (m : ℝ) (T : Tree) (v : Address)
    (B : Set BoundaryRay) (hB : MeasurableSet B) :
    limitUniform m T (B∩addressCone v)=limitUniform m T (addressCone v)*limitUniform m (below T v) (prependRay v ⁻¹' B) := by
  unfold limitUniform
  rw [choiceFlow_consistency _ v hB]
  simp only [below_below]

theorem limitUniform_illegal_zero (m : ℝ) (hm : 0<m) (T : Tree) (hT : GoodPopulation m T)
    (v : Address) (h : ¬Legal T v) : limitUniform m T (addressCone v)=0 := by
  induction v using List.reverseRecOn with
  | nil => exact False.elim (h trivial)
  | append_singleton v i ih =>
    change choiceFlow _ (addressCone (v++[i]))=0
    rw [choiceFlow_cone_append,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    change limitUniform m T (addressCone v)*weightLaw (popLimit m) (below T v) i=0
    by_cases hL : Legal T v
    · have hnot : ¬i<(below T v) [] := fun hi=>h ((legal_append T v [i]).mpr ⟨hL,hi,trivial⟩)
      have ht : 0<childTotal (popLimit m) (below T v) := by rw [total_eq_of_good hm hT v]; exact mul_pos hm (hT v).1
      simp [weightLaw,ht,childMass,hnot]
    · rw [ih hL,zero_mul]

theorem limitUniform_supported (m : ℝ) (hm : 0<m) (T : Tree) (hT : GoodPopulation m T) :
    limitUniform m T (treeBoundary T)ᶜ=0 := by
  have he : (treeBoundary T)ᶜ ⊆ ⋃ v : Address,⋃ (_ : ¬Legal T v),addressCone v := by
    intro x hx
    change ¬∀ n,Legal T (rayPrefix x.seq n) at hx
    obtain ⟨n,hn⟩:=not_forall.mp hx
    exact mem_iUnion.mpr ⟨rayPrefix x.seq n,mem_iUnion.mpr ⟨hn,by simp [addressCone]⟩⟩
  apply measure_mono_null he
  exact measure_iUnion_null (fun v=>measure_iUnion_null (fun hn=>limitUniform_illegal_zero m hm T hT v hn))

theorem measurable_childMass (W : Tree→ℝ) (hW : Measurable W) (i : ℕ) :
    Measurable (fun T=>childMass W T i) :=
  ((hW.comp (measurable_below [i])).max measurable_const).ite (measurableSet_lt measurable_const (measurable_pi_apply [])) measurable_const

theorem measurable_childTotal (W : Tree→ℝ) (hW : Measurable W) : Measurable (childTotal W) := by
  have E (T : Tree) : childTotal W T=
      generationTestReal T 1 (fun U=>max 0 (W U)) := by
    rw [generationTestReal_succ]
    unfold childTotal
    apply Finset.sum_congr rfl
    intro i hi
    simp [childMass,Finset.mem_range.mp hi,generationTestReal_zero]
  rw [show childTotal W=(fun T=>generationTestReal T 1 (fun U=>max 0 (W U))) from funext E]
  exact measurable_generationTestReal _ (measurable_const.max hW)

theorem measurable_weightLaw (W : Tree→ℝ) (hW : Measurable W) (i : ℕ) :
    Measurable (fun T=>weightLaw W T i) := by
  have E (T : Tree) : weightLaw W T i=if 0<childTotal W T then
      ENNReal.ofReal (childMass W T i/childTotal W T) else if i=0 then 1 else 0 := by
    by_cases h : 0<childTotal W T
    · simp [weightLaw,h]
    · simp [weightLaw,h,PMF.pure_apply]
  rw [show (fun T=>weightLaw W T i)=(fun T=>if 0<childTotal W T then
    ENNReal.ofReal (childMass W T i/childTotal W T) else if i=0 then 1 else 0) from funext E]
  exact ((measurable_childMass W hW i).div (measurable_childTotal W hW)).ennreal_ofReal.ite
    (measurableSet_lt measurable_const (measurable_childTotal W hW)) measurable_const

theorem measurable_limitUniform_cone (m : ℝ) (v : Address) :
    Measurable (fun T=>limitUniform m T (addressCone v)) := by
  induction v using List.reverseRecOn with
  | nil => simpa [limitUniform] using (measurable_const : Measurable (fun _ : Tree=>(1:ℝ≥0∞)))
  | append_singleton v i ih =>
    have E (T : Tree) : limitUniform m T (addressCone (v++[i])) =
        limitUniform m T (addressCone v)*weightLaw (popLimit m) (below T v) i := by
      unfold limitUniform
      rw [choiceFlow_cone_append,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    rw [show (fun T=>limitUniform m T (addressCone (v++[i])))=(fun T=>limitUniform m T (addressCone v)*weightLaw (popLimit m) (below T v) i) from funext E]
    exact ih.mul ((measurable_weightLaw _ (measurable_popLimit m) i).comp (measurable_below v))

#print axioms limitUniform_consistency
#print axioms limitUniform_supported
#print axioms measurable_limitUniform_cone
end
end KiwiLean.S0012
