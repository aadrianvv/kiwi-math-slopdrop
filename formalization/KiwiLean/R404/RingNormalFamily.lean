import KiwiLean.R404.RingAnalyticGluing

/-! # One conformal limit on every interior room, without a boundary assumption -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter
open scoped Topology NNReal BoundedContinuousFunction

theorem normal_family_with_lower (F : ℕ → ℂ → ℂ)
    (A : (j : ℕ) → ℕ → closedBall (0:ℂ) (exhaustRadius j) →ᵇ ℂ)
    (Aeq : ∀ j n x, A j n x = F n x)
    (K : ℕ → ℝ≥0) (B : ℕ → ℝ) (bounds : ∀ j i x, ‖A j i x‖ ≤ B j)
    (lip : ∀ j i, LipschitzWith (K j) (A j i))
    (holo : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (zero : ∀ n, F n 0 = 0) (slope : ∀ n, deriv (F n) 0 = 1)
    (d : ℝ → ℝ)
    (low : ∀ {r : ℝ}, r<1 → ∀ i x y, ‖x‖≤r → ‖y‖≤r →
      dist x y ≤ d r * dist (F i x) (F i y)) :
    ∃ H : ℂ → ℂ, ∃ u : ℕ → ℕ, StrictMono u ∧
      TendstoLocallyUniformlyOn (F ∘ u) H atTop (ball 0 1) ∧
      (∀ r < 1, TendstoUniformlyOn (F ∘ u) H atTop (closedBall 0 r)) ∧
      DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧ deriv H 0 = 1 ∧
      InjOn H (ball 0 1) ∧
      ∀ {r : ℝ}, r<1 → ∀ x y, ‖x‖≤r → ‖y‖≤r →
        dist x y ≤ d r * dist (H x) (H y) := by
  obtain ⟨G,u,mono,lim⟩ := simultaneous_compact_rooms A K B bounds lip
  obtain ⟨H,loc,unif⟩ := glue_room_limits F u A Aeq G lim
  obtain ⟨hd,hz,hs⟩ := normalized_holomorphic_limit loc holo zero slope
  have full (r : ℝ) (hr : r < 1) : TendstoUniformlyOn (F ∘ u) H atTop (closedBall 0 r) := by
    obtain ⟨j,hj⟩ := exhaust_above hr
    exact (unif j).mono (closedBall_subset_closedBall hj.le)
  have lower {r : ℝ} (hr : r < 1) (x y : ℂ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      dist x y ≤ d r * dist (H x) (H y) := by
    have hu := full r hr
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_const_nhds.mul ((hu.tendsto_at (mem_closedBall_zero_iff.mpr hx)).dist
        (hu.tendsto_at (mem_closedBall_zero_iff.mpr hy))))
      (fun i => low hr (u i) x y hx hy)
  refine ⟨H,u,mono,loc,full,hd,hz,hs,?_,lower⟩
  intro x hx y hy he
  have small := max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
  apply dist_le_zero.mp
  simpa only [he,dist_self,mul_zero] using lower small x y (le_max_left ..) (le_max_right ..)

#print axioms normal_family_with_lower
end KiwiLean.R404.RingTransfer
