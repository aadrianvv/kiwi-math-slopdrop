import KiwiLean.S0005.Radial
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! S0005. Invert all moments on the union of compactly supported
probability laws. The code need only be continuous on each compact
family. In particular no uniform deterministic support bound is needed. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Topology BoundedContinuousFunction
set_option autoImplicit false

theorem decoder_of_compacts {Y X : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace X] (x₀ : X)
    (K : ℕ → Set X) (code : X → Y)
    (hc : ∀ i T, IsClosed T → IsCompact (code '' (K i ∩ T)))
    (inj : InjOn code (⋃ i, K i)) :
    ∃ D : Y → X, @Measurable Y X _ (borel X) D ∧ ∀ x ∈ ⋃ i, K i, D (code x) = x := by
  classical
  let S := ⋃ i, K i
  let D := fun y => if h : ∃ x ∈ S, code x = y then h.choose else x₀
  have inv (x : X) (hx : x ∈ S) : D (code x) = x := by
    have e : ∃ z ∈ S, code z = code x := ⟨x,hx,rfl⟩
    rw [show D (code x) = e.choose from dite_eq_left e]
    exact inj e.choose_spec.1 hx e.choose_spec.2
  refine ⟨D,?_,inv⟩
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have meas (T : Set X) (cl : IsClosed T) : MeasurableSet (code '' (S ∩ T)) := by
    unfold S
    rw [iUnion_inter,image_iUnion]
    exact MeasurableSet.iUnion (fun i =>
      (hc i T cl).measurableSet)
  have m : MeasurableSet (code '' S) := by simpa using meas univ isClosed_univ
  apply measurable_of_isClosed
  intro T cl
  have eq : D ⁻¹' T = code '' (S ∩ T) ∪ ((code '' S)ᶜ ∩ (fun _ : Y => x₀) ⁻¹' T) := by
    ext y
    by_cases h : y ∈ code '' S
    · obtain ⟨x,hx,rfl⟩ := h
      rw [mem_preimage,inv x hx,mem_union,mem_inter_iff,mem_compl_iff]
      have h : code x ∈ code '' S := ⟨x,hx,rfl⟩
      simp only [h,not_true_eq_false,false_and,or_false]
      exact ⟨fun ht => ⟨x,⟨hx,ht⟩,rfl⟩,fun ⟨z,hz,e⟩ => inj hz.1 hx e ▸ hz.2⟩
    have ht : y ∉ code '' (S ∩ T) := fun hu => h (image_mono inter_subset_left hu)
    have de : D y = x₀ := dite_eq_right h
    simp [de,h,ht]
  rw [eq]
  exact (meas T cl).union (m.compl.inter (measurable_const cl.measurableSet))

#print axioms decoder_of_compacts
end KiwiLean.S0005
