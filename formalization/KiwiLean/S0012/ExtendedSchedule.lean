import KiwiLean.S0012.ScheduleFlow
import KiwiLean.S0012.InfiniteSubtree

/-! The flow is valid on every infinite locally finite tree, even if it has
leaves. On non-leafless subtrees use the uniform split among the children
which still have an infinite descendant tree; then evaluate the whole rule
again as usual at the selected child. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def liveChildren (T : Tree) : Finset ℕ := (Finset.range (T [])).filter fun i => InfiniteTree (below T [i])

@[simp] theorem liveChildren_mem (T : Tree) (i : ℕ) : i∈liveChildren T ↔ i<T [] ∧ InfiniteTree (below T [i]) := by
  simp [liveChildren]

theorem liveChildren_nonempty {T : Tree} (h : InfiniteTree T) : (liveChildren T).Nonempty := by
  obtain ⟨i,hi,hb⟩:=infinite_has_infinite_child h; exact ⟨i,(liveChildren_mem T i).mpr ⟨hi,hb⟩⟩

theorem measurable_liveChildren : Measurable liveChildren := by
  apply measurable_finset_iff.mpr; intro i; apply measurableSet_setOfPred.mp
  simp only [liveChildren_mem,Set.ofPred_and]
  exact (measurableSet_lt measurable_const (measurable_pi_apply [])).inter ((measurable_below [i]) measurableSet_infiniteTree)

def uniformChildLaw (A : Finset ℕ) : PMF ℕ := by
  classical
  by_cases h : A.Nonempty
  · apply PMF.ofFinset (fun i => ENNReal.ofReal (unifSplit A i)) A
    · rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => unifSplit_nonneg A i),sum_unifSplit A A (by rfl) h,ENNReal.ofReal_one]
    · intro i hi; simp [unifSplit,hi]
  · exact PMF.pure 0

namespace Schedule
variable (s : Schedule)

def extendedLaw (T : Tree) : PMF ℕ := if Leafless T then s.childLaw T else uniformChildLaw (liveChildren T)

theorem measurable_extendedLaw (i : ℕ) : Measurable (fun T => s.extendedLaw T i) := by
  have he (T : Tree) : s.extendedLaw T i=if Leafless T then s.childLaw T i else uniformChildLaw (liveChildren T) i := by
    by_cases h : Leafless T <;> simp [extendedLaw,h]
  simp_rw [he]
  exact (s.measurable_childLaw i).ite measurableSet_leafless ((measurable_of_countable (fun A => uniformChildLaw A i)).comp measurable_liveChildren)

theorem extendedLaw_live {T : Tree} (h : InfiniteTree T) {i : ℕ} (hi : s.extendedLaw T i ≠ 0) :
    i<T [] ∧ InfiniteTree (below T [i]) := by
  by_cases hl : Leafless T
  · have hpos := hl [] trivial
    have hb : i<T [] := by
      by_contra hb; exact hi (by simp [extendedLaw,hl,s.childLaw_apply T hpos,s.transition_off T (Nat.le_of_not_gt hb)])
    exact ⟨hb,leafless_infinite (leafless_below hl [i] ⟨hb,trivial⟩)⟩
  · apply (liveChildren_mem T i).mp
    by_contra ho
    have ho' : ¬(i<T [] ∧ InfiniteTree (below T [i])) := by simpa only [liveChildren_mem] using ho
    exact hi (by simp [extendedLaw,hl,uniformChildLaw,liveChildren_nonempty h,unifSplit,ho'])

def extendedFlow (T : Tree) : Measure BoundaryRay := choiceFlow (fun v => (s.extendedLaw (below T v)).toMeasure)

instance (T : Tree) : IsProbabilityMeasure (s.extendedFlow T) := by unfold extendedFlow; infer_instance

theorem extendedFlow_append (T : Tree) (v : Address) (i : ℕ) : s.extendedFlow T (addressCone (v++[i]))=
    s.extendedFlow T (addressCone v)*s.extendedLaw (below T v) i := by
  unfold extendedFlow
  exact (choiceFlow_cone_append _ v i).trans (by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)])

theorem extendedFlow_live_prefix {T : Tree} (hT : InfiniteTree T) (v : Address)
    (hp : s.extendedFlow T (addressCone v) ≠ 0) : Legal T v ∧ InfiniteTree (below T v) := by
  induction v using List.reverseRecOn with
  | nil => simpa using hT
  | append_singleton v i ih =>
    rw [s.extendedFlow_append] at hp
    have ⟨h0,h1⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨hL,hI⟩ := ih h0
    obtain ⟨hi,hs⟩ := s.extendedLaw_live hI h1
    exact ⟨(legal_append T v [i]).mpr ⟨hL,hi,trivial⟩,by simpa using hs⟩

theorem extendedFlow_supported {T : Tree} (hT : InfiniteTree T) : s.extendedFlow T (treeBoundary T)ᶜ=0 := by
  have he : (treeBoundary T)ᶜ ⊆ ⋃ v : Address,⋃ (_ : ¬Legal T v), addressCone v := by
    intro x hx; change ¬∀ n, Legal T (rayPrefix x.seq n) at hx
    obtain ⟨n,hn⟩:=not_forall.mp hx
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hn,by simp [addressCone]⟩⟩
  apply measure_mono_null he
  exact measure_iUnion_null (fun v => measure_iUnion_null (fun hn => by by_contra hp;exact hn (s.extendedFlow_live_prefix hT v hp).1))

theorem extendedFlow_leafless {T : Tree} (hl : Leafless T) : s.extendedFlow T=s.actualFlow T := by
  apply measure_ext_cones; intro v
  induction v using List.reverseRecOn with
  | nil => exact (choiceFlow_cone_nil _).trans (s.actualFlow_empty T).symm
  | append_singleton v i ih =>
    rw [s.extendedFlow_append,s.actualFlow_append,ih]
    by_cases hv : Legal T v
    · simp [extendedLaw,leafless_below hl v hv]
    · simp [s.actualFlow_illegal_zero T hl v hv]

theorem extendedFlow_consistent (T : Tree) (v : Address) {B : Set BoundaryRay} (hB : MeasurableSet B) :
    s.extendedFlow T (B∩addressCone v)=s.extendedFlow T (addressCone v)*s.extendedFlow (below T v) (prependRay v ⁻¹' B) := by
  unfold extendedFlow; simp only [below_below]; exact choiceFlow_consistency _ v hB

#print axioms extendedFlow_leafless
#print axioms extendedFlow_consistent
#print axioms extendedFlow_supported
end Schedule
end
end KiwiLean.S0012
