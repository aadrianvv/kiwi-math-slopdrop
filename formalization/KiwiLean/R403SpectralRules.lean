import KiwiLean.R403ProjectionTransfer

/-!
# R403: spectral set calculus from scalar masses

Assuming individual orthogonal projections with the prescribed scalar
masses, the intersection and disjoint-union identities are consequences,
not additional assumptions on the joint action.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.HasMoments

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}
    (ht : HasMoments P T) (hp : ∀ s, MeasurableSet s → IsStarProjection (P s))
    {s u : Set E}

include ht in
omit [CompleteSpace H] in
lemma mass_add (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hd : Disjoint s u) (x : H) :
    ‖P (s ∪ u) x‖ ^ 2 = ‖P s x‖ ^ 2 + ‖P u x‖ ^ 2 := by
  obtain ⟨σ, hf, he, _⟩ := ht x
  rw [← he _ (hs.union hu), ← he _ hs, ← he _ hu]
  exact measureReal_union hd hu

include ht hp in
lemma union (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hd : Disjoint s u) (x : H) :
    P (s ∪ u) x = P s x + P u x := by
  have hh : ‖P (s ∪ u) - (P s + P u)‖ ≤ 0 := by
    apply Transfer.norm_le_of_diagonal ((hp _ (hs.union hu)).isSelfAdjoint.sub
      ((hp _ hs).isSelfAdjoint.add (hp _ hu).isSelfAdjoint)) le_rfl
    intro z
    rw [sub_apply, add_apply, inner_sub_right, inner_add_right, map_sub, map_add,
      Transfer.projection_diagonal (hp _ (hs.union hu)), Transfer.projection_diagonal (hp _ hs),
      Transfer.projection_diagonal (hp _ hu), ht.mass_add hs hu hd, sub_self, abs_zero, zero_mul]
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp hh)]
  rfl

include ht hp in
lemma disjoint (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hd : Disjoint s u) (x : H) : P s (P u x) = 0 := by
  have h := (P (s ∪ u)).le_of_opNorm_le (Trace.operator_norm_le_one (hp _ (hs.union hu))) (P u x)
  rw [one_mul] at h
  have he := ht.mass_add hs hu hd (P u x)
  rw [← mul_apply_eq_comp (P u), (hp _ hu).isIdempotentElem.eq] at he
  rw [← norm_eq_zero, ← sq_eq_zero_iff]
  linarith [sq_nonneg ‖P s (P u x)‖, pow_le_pow_left₀ (norm_nonneg _) h 2]

include ht hp in
lemma smaller (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hi : s ⊆ u) (x : H) : P s (P u x) = P s x := by
  obtain ⟨σ, hf, he, _⟩ := ht (P u x - x)
  have h : σ.real s ≤ σ.real u := measureReal_mono hi
  rw [measureReal_def, measureReal_def, he _ hs, he _ hu, map_sub, map_sub,
    ← mul_apply_eq_comp (P u), (hp _ hu).isIdempotentElem.eq, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0)] at h
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm h (sq_nonneg _)

include ht hp in
theorem spectral : Spectral P where
  inter := by
    intro s u hs hu x
    have h := ht.union hp (hs.diff hu) (hs.inter hu) disjoint_sdiff_inter (P u x)
    rw [sdiff_union_inter, ht.disjoint hp (hs.diff hu) hu disjoint_sdiff_left,
      ht.smaller hp (hs.inter hu) hu inter_subset_right, zero_add] at h
    exact h
  union := ht.union hp
  scalar := by
    intro x
    obtain ⟨σ, hf, he, _⟩ := ht x
    exact ⟨σ, hf, he⟩

#print axioms spectral

end KiwiLean.R403.HasMoments
