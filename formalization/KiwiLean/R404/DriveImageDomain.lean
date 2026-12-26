import KiwiLean.R404.DriveNeighborhoods

/-! Local-uniform convergence with nonvanishing derivative at the
origin gives a limiting open connected image. Concentric exhaustion of
the varying images suffices to retain its compact subsets. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem interior_domain {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {m : ℝ} {A : ℕ → Set ℂ}
    (diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (inj : ∀ n, InjOn (F n) (ball 0 1)) (zero : ∀ n, F n 0 = 0)
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn F f atTop (closedBall 0 r))
    (mp : 0 < m) (lower : ∀ᶠ n in atTop, m ≤ ‖deriv (F n) 0‖)
    (inside : ∀ r : ℝ, r < 1 → ∀ᶠ n in atTop, F n '' ball 0 r ⊆ A n) :
    IsOpen (f '' ball 0 1) ∧ IsPreconnected (f '' ball 0 1) ∧ 0 ∈ f '' ball 0 1 ∧
      Exhausts A (f '' ball 0 1) := by
  have cont := fun n => (diff n).continuousOn
  have near (x : ℂ) (hx : x ∈ f '' ball 0 1) :
      ∃ d : ℝ, 0 < d ∧ ball x d ⊆ f '' ball 0 1 ∧ ∀ᶠ n in atTop, ball x d ⊆ A n := by
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨r,d,rs,dp,b⟩ := margin_persists diff inj lim mp lower hz
    refine ⟨d,dp,?_,?_⟩
    · exact fun _ hy => inner_ball (lim r rs) cont rs (b.mono fun _ u => u hy)
    filter_upwards [b,inside r rs] with n a h using a.trans h
  have fc : ContinuousOn f (ball 0 1) := by
    intro x hx
    obtain ⟨r,p,q⟩ := exists_between (mem_ball_zero_iff.mp hx)
    have sub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball q
    have e := (lim r q).continuousOn (Eventually.of_forall (fun n => (cont n).mono sub)).frequently
    exact (e.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr p))
      ball_subset_closedBall)).continuousWithinAt
  refine ⟨Metric.isOpen_iff.mpr ?_,(convex_ball (0:ℂ) 1).isPreconnected.image f fc,?_,
    finite_capture ?_⟩
  · intro x hx
    obtain ⟨d,p,q,_⟩ := near x hx
    exact ⟨d,p,q⟩
  · have a := (lim 0 zero_lt_one).tendsto_at (mem_closedBall_self le_rfl)
    exact ⟨0,mem_ball_self zero_lt_one,tendsto_nhds_unique a
      (by simp_rw [zero];exact tendsto_const_nhds)⟩
  intro x hx
  obtain ⟨d,p,_,q⟩ := near x hx
  exact ⟨d,p,q⟩

#print axioms interior_domain

end
end KiwiLean.R404.Triangular.Drive
