import KiwiLean.R404.DriveBounded

/-! A converse to compact-disk inclusion. A connected open set whose
compact subsets are eventually inside must lie in the limiting chart
image, via analytic continuation of inverse bounds from the origin. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def Exhausts (A : ℕ → Set ℂ) (D : Set ℂ) :=
  ∀ C : Set ℂ, IsCompact C → C ⊆ D → ∀ᶠ n in atTop, C ⊆ A n

theorem limit_point {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {y : ℂ}
    (cont : ∀ n, ContinuousOn (F n) (ball 0 1))
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn F f atTop (closedBall 0 r))
    (inward : Away g y) (back : ∀ᶠ n in atTop, F n (g n y) = y) :
    y ∈ f '' ball 0 1 := by
  obtain ⟨r,rs,inside⟩ := inward
  have sub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball rs
  have cf := (lim r rs).continuousOn
    (Eventually.of_forall (fun n => (cont n).mono sub)).frequently
  have compact := (isCompact_closedBall _ _).image_of_continuousOn cf
  apply image_mono sub
  rw [← compact.isClosed.closure_eq,Metric.mem_closure_iff]
  intro e ep
  obtain ⟨n,ok,eq,close⟩ := (inside.and (back.and (Metric.tendstoUniformlyOn_iff.mp
    (lim r rs) e ep))).exists
  have m := mem_closedBall_zero_iff.mpr ok
  refine ⟨f (g n y),⟨_,m,rfl⟩,?_⟩
  rw [dist_comm]
  simpa only [eq] using close _ m

theorem kernel_upper {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {A : ℕ → Set ℂ}
    (cont : ∀ n, ContinuousOn (F n) (ball 0 1))
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn F f atTop (closedBall 0 r))
    (zero : ∀ n, g n 0 = 0)
    (diff : ∀ n, DifferentiableOn ℂ (g n) (A n))
    (into : ∀ n, MapsTo (g n) (A n) (ball 0 1))
    (inverse : ∀ n, LeftInvOn (F n) (g n) (A n))
    {D : Set ℂ} (openD : IsOpen D) (connected : IsPreconnected D)
    (base : (0:ℂ) ∈ D) (covered : Exhausts A D) : D ⊆ f '' ball 0 1 := by
  have near (x : ℂ) (hx : x ∈ D) :
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball x d) ∧
        MapsTo (g n) (ball x d) (ball 0 1) := by
    obtain ⟨d,dp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (openD.mem_nhds hx)
    refine ⟨d,dp,?_⟩
    filter_upwards [covered _ (isCompact_closedBall x d) sub] with n ok
    have le := ball_subset_closedBall.trans ok
    exact ⟨(diff n).mono le,fun _ m => into n (le m)⟩
  intro y hy
  apply limit_point cont lim (propagate connected base zero near y hy)
  filter_upwards [covered _ isCompact_singleton (singleton_subset_iff.mpr hy)] with n ok
  exact inverse n (ok (mem_singleton y))

#print axioms kernel_upper

end
end KiwiLean.R404.Triangular.Drive
