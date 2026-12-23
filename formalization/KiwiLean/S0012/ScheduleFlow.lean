import KiwiLean.S0012.RouteMeasurable
import KiwiLean.S0012.FlowConsistency
import KiwiLean.S0012.ConeBorel

/-! The exact scalar transition has now become a Borel map from rooted
trees to genuine boundary probabilities. Its conditional probabilities
are the same rule on the descendant; every legal cone has positive mass. -/
namespace KiwiLean.S0012.Schedule
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

variable (s : Schedule)

def actualFlow (T : Tree) : Measure BoundaryRay :=
  choiceFlow (fun v => (s.childLaw (below T v)).toMeasure)

instance (T : Tree) : IsProbabilityMeasure (s.actualFlow T) := by
  unfold actualFlow; infer_instance

theorem actualFlow_append (T : Tree) (v : Address) (i : ℕ) :
    s.actualFlow T (addressCone (v++[i]))=s.actualFlow T (addressCone v)*s.childLaw (below T v) i := by
  unfold actualFlow
  exact (choiceFlow_cone_append _ v i).trans (by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)])

@[simp] theorem actualFlow_empty (T : Tree) : s.actualFlow T (addressCone [])=1 := choiceFlow_cone_nil _

theorem measurable_actualFlow_cone (v : Address) : Measurable (fun T => s.actualFlow T (addressCone v)) := by
  induction v using List.reverseRecOn with
  | nil => simpa only [actualFlow_empty] using (measurable_const : Measurable (fun _ : Tree => (1:ℝ≥0∞)))
  | append_singleton v i ih =>
    simp only [s.actualFlow_append]
    exact ih.mul ((s.measurable_childLaw i).comp (measurable_below v))

theorem measurable_actualFlow {B : Set BoundaryRay} (hB : MeasurableSet B) :
    Measurable (fun T => s.actualFlow T B) := measurable_flow_of_cones _ s.measurable_actualFlow_cone hB

theorem actualFlow_consistent (T : Tree) (v : Address) {B : Set BoundaryRay} (hB : MeasurableSet B) :
    s.actualFlow T (B ∩ addressCone v)=s.actualFlow T (addressCone v)*s.actualFlow (below T v) (prependRay v ⁻¹' B) := by
  unfold actualFlow
  simp only [below_below]
  exact choiceFlow_consistency _ v hB

theorem actualFlow_legal_positive (T : Tree) (v : Address) (h : Legal T v) : 0 < s.actualFlow T (addressCone v) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    obtain ⟨hl,hi⟩ := (legal_append T v [i]).mp h
    rw [s.actualFlow_append,s.childLaw_apply _ ((Nat.zero_le i).trans_lt hi.1)]
    exact ENNReal.mul_pos (ih hl).ne' (ENNReal.ofReal_pos.mpr (s.transition_pos (below T v) hi.1)).ne'

theorem actualFlow_illegal_zero (T : Tree) (hleaf : ∀ v, Legal T v → 0<T v) (v : Address) (h : ¬Legal T v) :
    s.actualFlow T (addressCone v)=0 := by
  induction v using List.reverseRecOn with
  | nil => exact False.elim (h trivial)
  | append_singleton v i ih =>
    rw [s.actualFlow_append]
    by_cases hL : Legal T v
    · have hnot : ¬ i < (below T v) [] := fun hi => h ((legal_append T v [i]).mpr ⟨hL,hi,trivial⟩)
      rw [s.childLaw_apply _ (by simpa [below] using hleaf v hL),s.transition_off _ (Nat.le_of_not_gt hnot),ENNReal.ofReal_zero,mul_zero]
    · rw [ih hL,zero_mul]

theorem actualFlow_supported (T : Tree) (hleaf : ∀ v, Legal T v → 0<T v) :
    s.actualFlow T (treeBoundary T)ᶜ=0 := by
  have he : (treeBoundary T)ᶜ ⊆ ⋃ v : Address, ⋃ (_ : ¬Legal T v), addressCone v := by
    intro x hx
    change ¬∀ n, Legal T (rayPrefix x.seq n) at hx
    obtain ⟨n,hn⟩ := not_forall.mp hx
    exact Set.mem_iUnion.mpr ⟨rayPrefix x.seq n,Set.mem_iUnion.mpr ⟨hn,by simp [addressCone]⟩⟩
  apply measure_mono_null he
  exact measure_iUnion_null (fun v => measure_iUnion_null (fun hn => s.actualFlow_illegal_zero T hleaf v hn))

#print axioms actualFlow_supported
#print axioms actualFlow_consistent
#print axioms actualFlow_legal_positive
#print axioms measurable_actualFlow
end
end KiwiLean.S0012.Schedule
