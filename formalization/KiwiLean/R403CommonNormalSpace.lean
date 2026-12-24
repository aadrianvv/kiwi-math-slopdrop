import KiwiLean.R403InvariantIntersection

/-! # The common fixed space for any two spanning normal lines

This compares submodules in the ambient L² space, not abstractly
isomorphic copies. Thus their orthogonal projections agree as well.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403.Transfer.Action

variable {E X I J G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) {α : I → E} {β : J → E} {n : G → E}

theorem normalSpace_eq_sum (ha : ∀ t, α t ∈ range n) (hb : ∀ t, β t ∈ range n)
    (hs : ∀ g, ∃ s t, n g = α s + β t) :
    normalSpace a n 0 = normalSpace a (Sum.elim α β) 0 := by
  ext x
  rw [invariants_inf,Submodule.mem_inf,mem_invariants_iff,mem_invariants_iff,mem_invariants_iff]
  constructor
  · intro hx
    constructor
    · intro t
      obtain ⟨g,hg⟩ := ha t
      rw [← hg,hx]
    · intro t
      obtain ⟨g,hg⟩ := hb t
      rw [← hg,hx]
  rintro ⟨h₁,h₂⟩ g
  obtain ⟨s,t,he⟩ := hs g
  rw [he,a.koopman_add,h₂,h₁]

end KiwiLean.R403.Transfer.Action
