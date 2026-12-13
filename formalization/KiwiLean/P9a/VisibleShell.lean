import KiwiLean.P9a.VisibleCount
import KiwiLean.P9a.ShellVolume

/-! The quantitative local-to-global inequality on one occupied scale. -/
namespace KiwiLean.P9a.Geometry.Frame
open Set MeasureTheory Metric
open scoped Classical
noncomputable section

variable {j : ℕ} {P : Poly (j+1)} (F : Frame P) (μ : Measure (Space (j+1)))
    [μ.IsAddHaarMeasure] {s C a : ℝ} {n : ZVec (j+1) → Space (j+1)}
    {U : Finset (ZVec (j+1))}

def layerCost (d : ℕ) := 32*(d:ℝ)^3+1

theorem point_count (hs : 0 < s) (hs' : s ≤ capRadius (j+1))
    (hu : F.Assigned n U s) (he : U.Nonempty)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ∀ Q : Poly j, (Q.vertices.card : ℝ) ≤ C * (Q.pts.card : ℝ) ^ a) (y : Space (j+1)) :
    ((U.filter fun z ↦ y ∈ capBall (site F.g F.o z) (n z) (capRadius (j+1)) s).card : ℝ) ≤
      C * layerCost (j+1) * (F.budget μ s)^a := by
  let T := U.filter fun z ↦ y ∈ capBall (site F.g F.o z) (n z) (capRadius (j+1)) s
  have ht : T ⊆ U := Finset.filter_subset _ _
  have hb : 1 ≤ F.budget μ s := F.budget_one μ (Nat.succ_pos _) hs hs' hu he
  have hk : 1 ≤ layerCost (j+1) := by unfold layerCost; exact le_add_of_nonneg_left (by positivity)
  change (T.card : ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, hq, hl, f, hf, hw⟩ := F.visible_hull μ (Nat.succ_pos _) hs hs'
    (n := n) ⟨ht.trans hu.1, fun z hz ↦ hu.2 z (ht hz)⟩ hne y
    (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  have hk' : ((Q.pts.image f).card : ℝ) ^ (1-a) ≤ layerCost (j+1) := by
    refine (Real.rpow_le_rpow (by positivity) (show _ ≤ layerCost (j+1) from hw)
      (sub_nonneg.mpr ha')).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hk (sub_le_self 1 ha)).trans_eq (Real.rpow_one _)
  refine ((Nat.cast_le.mpr (Finset.card_le_card hq)).trans
    (Q.total_slice hf hC ha ha' h)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hk' (Real.rpow_le_rpow (by positivity) hl ha) (by positivity) (by positivity)) hC

set_option maxHeartbeats 500000 in
theorem scale_shell (hs : 0 < s) (hs' : s ≤ capRadius (j+1))
    (hu : F.Assigned n U s) (he : U.Nonempty)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ∀ Q : Poly j, (Q.vertices.card : ℝ) ≤ C * (Q.pts.card : ℝ) ^ a) :
    (U.card : ℝ) * (s^(j+1) * μ.real (closedBall 0 1)) ≤
      (C * layerCost (j+1) * (F.budget μ s)^a) *
      ((((j+1:ℕ):ℝ) * (3*s/capRadius (j+1))) * (Real.exp 1 * μ.real F.K)) := by
  have hd : 0 < j+1 := Nat.succ_pos _
  have hr := cap_pos hd
  have hD : 0 < Module.finrank ℝ (Space (j+1)) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have hb := F.budget_one μ hd hs hs' hu he
  have he' : capRadius (j+1)+s ≤ 1/(Module.finrank ℝ (Space (j+1)):ℝ)*coreRadius (j+1) := by
    rw [finrank_euclideanSpace_fin]
    refine (add_le_add (cap_fit hd) (hs'.trans (cap_fit hd))).trans_eq ?_
    ring
  have ho := outer_volume μ hD F.compact F.convex F.inner F.subset he'
  have hc : Convex ℝ (body F.g F.o P) := convex_convexHull ℝ _
  have hz : site F.g F.o F.o ∈ body F.g F.o P := subset_convexHull ℝ _ ⟨_, F.ho, rfl⟩
  have hM : 0 ≤ C * layerCost (j+1) * (F.budget μ s)^a := by unfold layerCost; positivity
  have hh := shell_incidence μ (x := site F.g F.o) (n := n) (U := U)
    hD (body_compact _ _ P) hc hz hr hs (fun i hi ↦ (hu.2 i hi).1)
    hM (F.point_count μ hs hs' hu he hC ha ha' h)
  rw [finrank_euclideanSpace_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho (by positivity)) hM)

#print axioms scale_shell
end
end KiwiLean.P9a.Geometry.Frame
