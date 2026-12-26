import KiwiLean.R398.PeelSquareSchwarz

/-! A preconnected open set eventually covered on compact subsets by
varying conformal images stays strictly inside in inverse coordinates.
The local Schwarz estimate propagates the margin from the origin. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def Away (g : ℕ → ℂ → ℂ) (z : ℂ) :=
  ∃ r : ℝ, r < 1 ∧ ∀ᶠ n in atTop, ‖g n z‖ ≤ r

theorem propagate {g : ℕ → ℂ → ℂ} {D : Set ℂ} (connected : IsPreconnected D)
    (base : (0:ℂ) ∈ D) (zero : ∀ n, g n 0 = 0)
    (near : ∀ x ∈ D, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (g n) (ball x d) ∧ MapsTo (g n) (ball x d) (ball 0 1)) :
    ∀ x ∈ D, Away g x := by
  have local_eq (x : ℂ) (hx : x ∈ D) : ∀ᶠ y in 𝓝[D] x, Away g x ↔ Away g y := by
    obtain ⟨d,dp,lim⟩ := near x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x
      (show 0 < d/15 by positivity))] with y hy
    have e : ∀ᶠ n in atTop, dist (g n y) (g n x) ≤ (1-‖g n x‖)/7 := by
      filter_upwards [lim] with n hn
      exact Banks.schwarz_close dp hn.1 hn.2 (mem_ball.mp hy).le
    constructor
    · rintro ⟨r,rs,h⟩
      refine ⟨(1+6*r)/7,by linarith,?_⟩
      filter_upwards [e,h] with n en hn
      linarith [norm_sub_norm_le (g n y) (g n x),dist_eq_norm (g n y) (g n x)]
    rintro ⟨r,rs,h⟩
    refine ⟨(1+7*r)/8,by linarith,?_⟩
    filter_upwards [e,h] with n en hn
    rw [dist_comm,dist_eq_norm] at en
    linarith [norm_sub_norm_le (g n x) (g n y)]
  intro x hx
  have e := connected.induction₂ (fun x y => Away g x ↔ Away g y) local_eq
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) base hx
  exact e.mp ⟨0,zero_lt_one,.of_forall fun n => by simp [zero]⟩

#print axioms propagate

end
end KiwiLean.R404.Triangular.Drive
