import KiwiLean.R403ConditionalInvariants

/-! For the concrete Koopman action, conditioning successively on the
invariants of two directions is the same as projecting onto their common
invariants. This version identifies the projection without an ergodicity
assumption. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ

theorem invariants_inf :
    normalSpace a (Sum.elim t s) 0 = normalSpace a t 0 ⊓ normalSpace a s 0 := by
  ext x
  rw [Submodule.mem_inf, mem_invariants_iff, mem_invariants_iff, mem_invariants_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩,
    fun ⟨ht, hs⟩ i ↦ Sum.casesOn i ht hs⟩

theorem invariants_sum_projection :
    (normalSpace a (Sum.elim t s) 0).starProjection =
      (normalSpace a t 0).starProjection ∘L (normalSpace a s 0).starProjection := by
  ext x : 1
  apply (normalSpace a (Sum.elim t s) 0).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [invariants_inf, Submodule.mem_inf]
    change (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x) ∈
        normalSpace a t 0 ∧
      (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x) ∈
        normalSpace a s 0
    refine ⟨Submodule.starProjection_apply_mem _ _, ?_⟩
    have e := congrArg (fun A : H →L[ℂ] H => A x) (invariants_commute a t s).eq
    change (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x) =
      (normalSpace a s 0).starProjection ((normalSpace a t 0).starProjection x) at e
    rw [e]
    exact Submodule.starProjection_apply_mem _ _
  · intro y hy
    rw [invariants_inf, Submodule.mem_inf] at hy
    change ⟪x - (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x), y⟫ = 0
    have hsplit : x - (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x) =
        (x - (normalSpace a s 0).starProjection x) +
        ((normalSpace a s 0).starProjection x -
          (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x)) := by abel
    rw [hsplit, inner_add_left,
      (normalSpace a s 0).starProjection_inner_eq_zero x y hy.2,
      (normalSpace a t 0).starProjection_inner_eq_zero _ y hy.1, add_zero]

#print axioms invariants_sum_projection

end KiwiLean.R403.Transfer.Action
