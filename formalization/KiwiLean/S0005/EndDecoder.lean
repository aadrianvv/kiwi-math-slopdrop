import KiwiLean.S0005.TraceEnds
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # A Borel endpoint decoder on a full-measure family of good paths

The path itself may fail to be determined. On compact subfamilies
where the terminal value is constant on each trace fibre, the image of
a closed terminal condition is compact in the space of traces. -/
noncomputable section
namespace KiwiLean.S0005.Ends
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
set_option autoImplicit false

def imagePath (w : PathSpace) : Trace :=
  ⟨⟨range w,isCompact_range w.continuous⟩,range_nonempty w⟩

attribute [local instance] TopologicalSpace.vietoris

theorem imagePath_cont : Continuous imagePath := by
  apply NonemptyCompacts.isEmbedding_coe.continuous_iff.mpr
  apply vietoris.continuous_iff.mpr
  constructor
  · intro U hU
    exact ContinuousMap.isOpen_setOfPred_range_subset hU
  intro F hF
  change IsClosed {w : PathSpace | range w ⊆ F}
  simp only [range_subset_iff,ofPred_forall]
  exact isClosed_iInter fun t => hF.preimage (show Continuous (fun w : PathSpace => w t) by fun_prop)

def Good (w : PathSpace) : Prop := w 0 = 0 ∧ SimpleCuts w ∧ TailCuts w

theorem inverse_on {K : ℕ → Set PathSpace} (c : ∀ i, IsCompact (K i))
    (agree : ∀ w ∈ ⋃ i, K i, ∀ v ∈ ⋃ i, K i, range w = range v → v 1 = w 1) :
    ∃ D : Trace → ℂ, @Measurable _ _ (borel Trace) _ D ∧
      ∀ w ∈ ⋃ i, K i, D (imagePath w) = w 1 := by
  classical
  let S := ⋃ i, K i
  let D := fun y => if h : ∃ w ∈ S, imagePath w = y then h.choose 1 else (0:ℂ)
  have inv (w : PathSpace) (hw : w ∈ S) : D (imagePath w) = w 1 := by
    have e : ∃ v ∈ S, imagePath v = imagePath w := ⟨w,hw,rfl⟩
    rw [show D (imagePath w) = e.choose 1 from dite_eq_left e]
    exact agree w hw _ e.choose_spec.1
      (congrArg (fun T : Trace => (T : Set ℂ)) e.choose_spec.2.symm)
  refine ⟨D,?_,inv⟩
  let : MeasurableSpace Trace := borel Trace
  have : BorelSpace Trace := ⟨rfl⟩
  have m (T : Set PathSpace) (cl : IsClosed T) : MeasurableSet (imagePath '' (S ∩ T)) := by
    unfold S
    rw [iUnion_inter,image_iUnion]
    exact MeasurableSet.iUnion fun i => (((c i).inter_right cl).image imagePath_cont).measurableSet
  have ms : MeasurableSet (imagePath '' S) := by simpa using m univ isClosed_univ
  apply measurable_of_isClosed
  intro T cl
  have eq : D ⁻¹' T = imagePath '' (S ∩ {w | w 1 ∈ T}) ∪
      ((imagePath '' S)ᶜ ∩ (fun _ : Trace => (0:ℂ)) ⁻¹' T) := by
    ext y
    by_cases h : y ∈ imagePath '' S
    · obtain ⟨w,hw,rfl⟩ := h
      have h : imagePath w ∈ imagePath '' S := ⟨w,hw,rfl⟩
      simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,h,not_true_eq_false,
        false_and,or_false]
      constructor
      · intro t
        exact ⟨w,⟨hw,by change w 1 ∈ T; rwa [← inv w hw]⟩,rfl⟩
      rintro ⟨v,⟨hv,t⟩,e⟩
      rw [← e,inv v hv]
      exact t
    have n : y ∉ imagePath '' (S ∩ {w | w 1 ∈ T}) := fun t =>
      h (image_mono inter_subset_left t)
    have de : D y = 0 := dite_eq_right h
    simp [de,h,n]
  rw [eq]
  exact (m _ (cl.preimage (show Continuous (fun w : PathSpace => w 1) by fun_prop))).union
    (ms.compl.inter (measurable_const cl.measurableSet))

theorem inverse {K : ℕ → Set PathSpace} (c : ∀ i, IsCompact (K i))
    (ok : ∀ w ∈ ⋃ i, K i, Good w) :
    ∃ D : Trace → ℂ, @Measurable _ _ (borel Trace) _ D ∧
      ∀ w ∈ ⋃ i, K i, D (imagePath w) = w 1 := by
  apply inverse_on c
  intro w hw v hv eq
  obtain ⟨a,_,b⟩ := ok w hw
  obtain ⟨f,s,_⟩ := ok v hv
  exact endpoint_unique b s (a.trans f.symm) eq

#print axioms inverse
end KiwiLean.S0005.Ends
