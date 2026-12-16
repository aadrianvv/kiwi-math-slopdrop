import KiwiLean.R412.BracketProfile

/-!
# R412: the suppression comparison in a single lifted edge

For a large coarse gap of small directional distance, two sites well
inside the gap are close in the directional metric to both ends.
One is far enough from any specified comparison point to use the
coarse net. This also handles the reversed orientation of the gap.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Threshold.Chain

variable {X : Type*} {n : ℕ} {D lam : ℝ} (C : Chain X n D) {u v z w : X}

theorem gap_sites (hg : 10000*D ≤ C.ρ v - C.ρ u) (y : X) :
    ∃ a : X, C.ρ u + 10*D < C.ρ a ∧ C.ρ a + 10*D < C.ρ v ∧
      1000*D ≤ |C.ρ a - C.ρ y| := by
  have hd := C.unit_pos
  have hl := (C.bounds u).1
  have hr := (C.bounds v).2
  obtain ⟨i,hi,hi'⟩ := C.cover (show 0 ≤ C.ρ u + 2000*D by linarith) (by linarith)
  obtain ⟨j,hj,hj'⟩ := C.cover (show 0 ≤ C.ρ u + 7000*D by linarith) (by linarith)
  unfold r at hi hi' hj hj'
  rcases le_total (C.ρ y) (C.ρ u + 4500*D) with h|h
  · exact ⟨C.site j,by linarith,by linarith,
      (show 1000*D ≤ C.ρ (C.site j) - C.ρ y by linarith).trans (le_abs_self _)⟩
  · refine ⟨C.site i,by linarith,by linarith,?_⟩
    rw [abs_sub_comm]
    exact (show 1000*D ≤ C.ρ y - C.ρ (C.site i) by linarith).trans (le_abs_self _)

theorem remote_anchor (hg : 10000*D ≤ |C.ρ z - C.ρ w|) (h : pdist C.metric z w ≤ lam)
    (y : X) : ∃ a : X, pdist C.metric z a ≤ lam ∧ 1000*D ≤ |C.ρ a - C.ρ y| := by
  rcases le_total (C.ρ z) (C.ρ w) with hl|hl
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)] at hg
    obtain ⟨a,h1,h2,h3⟩ := C.gap_sites hg y
    exact ⟨a,((max_le_iff.mp (C.ordered _ _ _ h1 h2)).1.trans h),h3⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hg
    obtain ⟨a,h1,h2,h3⟩ := C.gap_sites hg y
    rw [pdist_sym] at h
    exact ⟨a,by rw [pdist_sym]; exact (max_le_iff.mp (C.ordered _ _ _ h1 h2)).2.trans h,h3⟩

def ended (x : X) := x = C.raw.left ∨ x = C.raw.right

def suppressed (lam : ℝ) (z : X) :=
  (∃ a : X, C.ended a ∧ pdist C.metric z a ≤ lam) ∨
    ∃ w : X, 10000*D ≤ |C.ρ z - C.ρ w| ∧ pdist C.metric z w ≤ lam

theorem suppression_anchor (h : C.suppressed lam z) (y : X) :
    ∃ a : X, pdist C.metric z a ≤ lam ∧
      (C.ended a ∨ 1000*D ≤ |C.ρ a - C.ρ y|) := by
  rcases h with ⟨a,ha,hd⟩|⟨w,hg,hd⟩
  · exact ⟨a,hd,Or.inl ha⟩
  · obtain ⟨a,h1,h2⟩ := C.remote_anchor hg hd y
    exact ⟨a,h1,Or.inr h2⟩

end KiwiLean.R412.Threshold.Chain
