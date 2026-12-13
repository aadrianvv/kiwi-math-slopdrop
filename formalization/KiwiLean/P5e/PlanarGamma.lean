import KiwiLean.P5e.PlanarUpper
import KiwiLean.P5e.MeanGrowth

/-! Uniformity over restrictions includes the optimal finite witness
set at every scale. Shared endpoints do not break monotonicity. -/
namespace KiwiLean.P5e
open MeasureTheory KiwiLean.P5d Visits Pieces Finset
open scoped Classical
noncomputable section

theorem attained_cells {d R : ℕ} (hR : 0 < R) (w : WalkPath d) :
    ∃ E : Set ↥unitInterval, MonotoneOn w E ∧
      P5d.count (R^2) w ≤ (timeCells R (Subtype.val '' E)).card := by
  obtain ⟨s,hs,⟨u,hu,hw⟩,he⟩ := count_attained (R^2) w
  refine ⟨u '' (s : Set ℕ),?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hw _ hi _ hj hij
    · exact le_of_eq (by rw [hij])
    · have h' := cell_order (by positivity) (hu j hj) (hu i hi) hij
      exact le_of_eq (congrArg w (le_antisymm h h'))
  rw [← he]
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨hs hi,(u i:ℝ),⟨u i,⟨i,hi,rfl⟩,rfl⟩,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (hu i hi).1
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact (hu i hi).2

theorem planar_gamma_lt_half {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure (WalkPath 2)}
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath 2)).map (endpoint axes) = planar 1) :
    gamma B < 1/2 := by
  obtain ⟨R,hR,hd,c,hc,hw⟩ := monotone_cells H h
  refine gamma_lt_half_of_counts H hR hd hc ?_
  filter_upwards [hw] with w he
  obtain ⟨K,hK,ht⟩ := he
  refine ⟨K,hK,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨E,hm,hu⟩ := attained_cells (show 0 < R^n by positivity) w
  exact le_trans (Nat.cast_le.mpr hu) (hn E hm)

#print axioms planar_gamma_lt_half
end
end KiwiLean.P5e