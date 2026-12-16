import KiwiLean.R412.LengthLoad

/-!
# R412: the integral of a clipped label oscillation

Charge exactly the interior of each observed range. In particular
a label meeting a directional support in zero or one point makes
no contribution. We only need a load hypothesis for strict crossings.
-/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold

variable {X I : Type*} {L : ℝ} (A : Family I X) (f : X → ℝ)

def crosses (S : Finset X) (f : X → ℝ) (q : ℝ) :=
  ∃ x ∈ S, ∃ y ∈ S, f x < q ∧ q < f y

theorem crossing_range (z : X) (S : Finset X) {q : ℝ}
    (h : q ∈ Set.Ioo (low z S f) (high z S f)) : crosses S f q := by
  rcases S.eq_empty_or_nonempty with hS|hn
  · subst S
    simp [low,high] at h
  obtain ⟨x,hx,hx'⟩ := low_realized z f hn
  obtain ⟨y,hy,hy'⟩ := high_realized z f hn
  exact ⟨x,hx,y,hy,hx' ▸ h.1,hy' ▸ h.2⟩

theorem oscillation_integral (z : X) (hf : ∀ x, f x ∈ Set.Icc (-1) 1)
    (hw : ∀ q, ∑ i ∈ A.labels with crosses (A.points i) f q, A.mass i ≤ L) :
    ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) f ≤ 2*L := by
  let S := fun i => Set.Ioo (low z (A.points i) f) (high z (A.points i) f)
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1) 1)
  have hc (U : I → Set ℝ) (hu : U = S) : ∀ q, ∑ i ∈ A.labels with q ∈ U i, A.mass i ≤ L := by
    intro q
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hw q)
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      rw [hu] at h2
      exact mem_filter.mpr ⟨h1,crossing_range f z _ h2⟩
    · exact fun i hi _ => A.nonnegative i (mem_filter.mp hi).1
  have he (i : I) : μ.real (S i ∩ Set.univ) = oscillation (A.points i) f := by
    have hu : S i ⊆ Set.Icc (-1) 1 := by
      intro q hq
      obtain ⟨x,_,y,_,hx,hy⟩ := crossing_range f z _ hq
      exact ⟨(hf x).1.trans hx.le,hy.le.trans (hf y).2⟩
    rw [Set.inter_univ,Measure.real_def,Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hu,← Measure.real_def]
    unfold S
    rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr (low_high _ _ _)),osc_eq z]
  have hμ : μ.real Set.univ = 2 := by
    rw [Measure.real_def,Measure.restrict_apply_univ,← Measure.real_def,Real.volume_real_Icc]
    norm_num
  have h := Adaptive.weighted_piece μ (A := A) (L := L) (S := S) (fun _ => measurableSet_Ioo)
    MeasurableSet.univ (hc S rfl)
  simp only [he,hμ] at h
  rwa [mul_comm 2]

end KiwiLean.R412.Threshold
