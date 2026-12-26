import Mathlib.Probability.UniformOn
import Mathlib.Tactic
/-! An actual finite uniform law, transported by any injection to its
finite range inside a countable discrete sample space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
theorem map_uniform_range {α β:Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] (f:α→β)(inj:Function.Injective f):
    (uniformOn (Set.univ:Set α)).map f=uniformOn (Set.range f) := by
  classical
  have E:((Finset.univ.image f:Finset β):Set β)=Set.range f := by ext x; simp
  have C:Measure.count (Set.range f)=(Fintype.card α:ℝ≥0∞):=by
    rw [←E,Measure.count_apply_finset,Finset.card_image_of_injective _ inj,Finset.card_univ]
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton _),
    uniformOn_univ,uniformOn,cond_apply (Set.finite_range f).measurableSet,C]
  by_cases hb:b∈Set.range f
  · obtain ⟨a,rfl⟩:=hb
    have H:f ⁻¹' {f a}={a}:=by ext x; exact inj.eq_iff
    have I:Set.range f ∩ {f a} = {f a}:=Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (Set.mem_range_self a))
    rw [H,I,Measure.count_singleton,Measure.count_singleton,one_div,mul_one]
  · have H:f ⁻¹' {b}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb ⟨x,hx⟩
    have I:Set.range f ∩ {b}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have e:x=b:=hx.2
      exact hb (e ▸ hx.1)
    simp [H,I]
#print axioms map_uniform_range
end KiwiLean.R007