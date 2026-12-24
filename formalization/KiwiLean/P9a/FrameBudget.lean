import KiwiLean.P9a.FrameScale

/-! Summing the visible groups gives the total estimate unless a globally
short integral normal exists. -/
namespace KiwiLean.P9a.Geometry.Frame
open Set MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {P : Poly d} (F : Frame P)

theorem assignment (hd : 0 < d)
    (ht : ¬ShortDual (transported F.g) ((d:ℝ)^3/capRadius d)) :
    ∃ (n : ZVec d → Space d) (k : ZVec d → ℕ), ∀ i,
      F.Assigned n (P.vertices.filter fun z ↦ k z = i) (grain (capRadius d) i) := by
  let : NeZero d := ⟨hd.ne'⟩
  have hh (z : ZVec d) (hz : z ∈ P.vertices) :
      ∃ (v : Space d) (i : ℕ), Supports (body F.g F.o P) (site F.g F.o z) v ∧
        Ready (transported F.g) v d (capRadius d) ((d:ℝ)^3) (grain (capRadius d) i) := by
    obtain ⟨v, hv⟩ := site_support F.g F.o hz
    obtain ⟨_, hb⟩ := F.dual
    obtain ⟨i, hi⟩ := axis_transition hv.2.1 (show (1 : ℝ) ≤ d by exact_mod_cast hd) (cap_pos hd)
      (by positivity) hb ht
    exact ⟨v, i, hv, hi⟩
  choose! n k h using hh
  refine ⟨n, k, fun i ↦ ⟨Finset.filter_subset _ _, ?_⟩⟩
  intro z hz
  obtain ⟨hz', rfl⟩ := Finset.mem_filter.mp hz
  exact h z hz'

variable {j : ℕ} {Q : Poly (j+1)}

set_option maxHeartbeats 600000 in
theorem large_branch (G : Frame Q)
    (ht : ¬ShortDual (transported G.g) (((j+1:ℕ):ℝ)^3/capRadius (j+1)))
    {C a δ : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 < δ)
    (hg : a+δ ≤ exponent (j+1:ℕ))
    (h : ∀ T : Poly j, (T.vertices.card : ℝ) ≤ C * (T.pts.card : ℝ) ^ a) :
    (Q.vertices.card : ℝ) ≤ C * scaleCost (j+1) * (1+2/δ) *
      (Q.pts.card : ℝ)^exponent (j+1:ℕ) := by
  have hp := Nat.succ_pos j
  let μ : Measure (Space (j+1)) := volume
  let : μ.IsAddHaarMeasure := inferInstanceAs (Measure.IsAddHaarMeasure (volume : Measure (Space (j+1))))
  obtain ⟨n, k, hn⟩ := G.assignment hp ht
  let I := Q.vertices.image k
  let U := fun i ↦ Q.vertices.filter fun z ↦ k z = i
  have he (i) (hi : i ∈ I) : (U i).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  have hh : Q.vertices.card = ∑ i ∈ I, (U i).card :=
    Finset.card_eq_sum_card_fiberwise (s := Q.vertices) (f := k) (t := I)
      (fun z hz ↦ Finset.mem_image_of_mem k hz)
  let Y := fun i ↦ G.budget μ (grain (capRadius (j+1)) i)
  have hr := cap_pos hp
  have hsum := dyadic_sum Y hd I
    (fun i hi ↦ G.budget_one μ hp (grain_pos hr i) (grain_le hr i) (hn i) (he i hi))
    (G.budget_sep μ hp)
  let B := C * scaleCost (j+1) * (Q.pts.card : ℝ)^exponent (j+1:ℕ)
  have hB : 0 ≤ B := by unfold B scaleCost layerCost; positivity
  calc
    _ = ∑ i ∈ I, ((U i).card : ℝ) := by rw [hh, Nat.cast_sum]
    _ ≤ ∑ i ∈ I, B * (Y i)^(-δ) := Finset.sum_le_sum fun i hi ↦
      G.scale_bound μ (grain_pos hr i) (grain_le hr i) (hn i) (he i hi) hC ha ha' hg h
    _ ≤ B * (1+2/δ) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hB
    _ = _ := by unfold B; ring

#print axioms assignment
#print axioms large_branch
end
end KiwiLean.P9a.Geometry.Frame
