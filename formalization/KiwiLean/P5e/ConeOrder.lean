import KiwiLean.P5e.ConeGraph

/-! Any cone whose increments have a bounded slope in a standard planar
projection admits the same strict upper bound. The slope can be arbitrary
but must be fixed before the sample path. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory KiwiLean.P5d Visits Pieces Spatial Real Filter Metric
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ}

def Ordered (K : Set (VectorD d)) (w : WalkPath d) (E : Set ↥unitInterval) :=
  ∀ s ∈ E, ∀ t ∈ E, s ≤ t → w t - w s ∈ K

def Dominates (A : VectorD d →L[ℝ] Plane) (K : Set (VectorD d)) (m : ℕ) :=
  ∀ x ∈ K, |(A x).2| ≤ (A x).1 * 2^m

theorem ordered_eligible {A : VectorD d →L[ℝ] Plane} {K : Set (VectorD d)} {m : ℕ}
    (hd : Dominates A K m) {w : WalkPath d} {E : Set ↥unitInterval} (he : Ordered K w E) :
    eligible (squashed m A) w (Subtype.val '' E) := by
  let P := fun t ↦ squashed m A (w t)
  have hh (s) (hs : s ∈ E) (t) (ht : t ∈ E) (hst : s ≤ t) :
      |(P t).2-(P s).2| ≤ (P t).1-(P s).1 := by
    have hu := hd _ (he s hs t ht hst)
    rw [map_sub,Prod.snd_sub,Prod.fst_sub] at hu
    simp only [P,squashed,ContinuousLinearMap.comp_apply,shrink_apply,← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
    exact (div_le_iff₀ (by positivity)).mpr hu
  obtain ⟨f,hf,hg⟩ := short_extension (E := E)
      (X := fun t ↦ (P t).1) (Y := fun t ↦ (P t).2) (by
        intro s hs t ht
        rcases le_total s t with h|h
        · rw [abs_sub_comm (P s).2,abs_sub_comm (P s).1]
          exact (hh s hs t ht h).trans (le_abs_self _)
        · exact (hh t ht s hs h).trans (le_abs_self _))
  exact ⟨E,f,rfl,hf,fun s hs t ht hst ↦ sub_nonneg.mp
    ((abs_nonneg _).trans (hh s hs t ht hst)),hg⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {A : VectorD d →L[ℝ] Plane} {K : Set (VectorD d)} {m : ℕ}
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath d)).map (endpoint A) = planar 1)
    (hd : Dominates A K m)
include H h hd

theorem ordered_cells :
    ∃ R : ℕ, 1 < R ∧ (∃ d : ℕ, R = 2^d) ∧ ∃ c < log (R:ℝ), ∀ᵐ w ∂(B : Measure (WalkPath d)),
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
        ∀ E : Set ↥unitInterval, Ordered K w E →
          ((timeCells (R^n) (Subtype.val '' E)).card:ℝ) ≤ L * exp (c*n) := by
  obtain ⟨R,hR,hdy,c,hc,hw⟩ := graph_cells m A H h
  refine ⟨R,hR,hdy,c,hc,?_⟩
  filter_upwards [hw] with w he
  obtain ⟨L,hL,ht⟩ := he
  refine ⟨L,hL,?_⟩
  filter_upwards [ht] with n hn
  exact fun E hE ↦ hn _ (ordered_eligible hd hE)

theorem ordered_cover :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 ∧ ∀ᵐ w ∂(B : Measure (WalkPath d)),
      ∀ E : Set ↥unitInterval, Ordered K w E →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
        (coveringNumber ε (Subtype.val '' E : Set ℝ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^α) := by
  obtain ⟨α,hα,hα',hw⟩ := graph_cover m A H h
  refine ⟨α,hα,hα',?_⟩
  filter_upwards [hw] with w he
  exact fun E hE ↦ he _ (ordered_eligible hd hE)

#print axioms ordered_cover
#print axioms ordered_cells
end
end KiwiLean.P5e.Squash