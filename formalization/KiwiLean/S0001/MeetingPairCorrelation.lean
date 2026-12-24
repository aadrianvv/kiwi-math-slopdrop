import KiwiLean.S0001.MeetingMixing
import KiwiLean.S0001.CutHeatProduct

open scoped BigOperators Matrix
open Matrix
open KiwiLean.S0001.Cut

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal observable, considered as a function on the pair state space. -/
noncomputable def pairCollision (p : ι → ℝ) (x : ι × ι) : ℝ :=
  collisionWeight p x.1 x.2

/-- Stationary mean exactly one for the independent pair. -/
theorem pair_collision_mass (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i,p i=1) :
    ∑ x, pairMass p x * pairCollision p x = 1 := by
  rw [Fintype.sum_prod_type]
  exact stationary_collision_mean p hp hs

/-- The actual independent-pair heat correlation of the weighted diagonal
    observable is one plus the nonreversible Hilbert--Schmidt excess. -/
theorem pair_collision_correlation (p : ι → ℝ) (a : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) (t : ℝ) :
    ∑ x, pairMass p x * pairCollision p x *
      (∑ z, heat (rateLap (pairMass p) (pairFlow p a)) t x z * pairCollision p z) =
      1 + gramExcess (orthLap p a) t := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  have he : (∑ x, ∑ y, ∑ u, ∑ v,
      pairMass p (x,y) * pairCollision p (x,y) *
        (heat (rateLap (pairMass p) (pairFlow p a)) t (x,y) (u,v) * pairCollision p (u,v))) =
      ∑ x, ∑ y, ∑ u, ∑ v,
        p x * p y * heat (rateLap p a) t x u * heat (rateLap p a) t y v *
          collisionWeight p x y * collisionWeight p u v := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [independent_pair_heat_entry p a hp t]
    unfold pairMass pairCollision
    dsimp
    ring
  rw [he, stationary_collision_correlation p (fun x z => heat (rateLap p a) t x z) hp,
    weighted_collision_orthGram p a hp t, ← heatGram_trace_eq_sum_sq]
  unfold gramExcess
  ring

/-- For every starting pair, the actual product law at the mixing time is
    within 1/4 of its stationary product law. -/
theorem pair_heat_tv_bound (p : ι → ℝ) (a h : ι → ι → ℝ) (H : ℝ) (x : ι×ι)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (ha : ∀ i j, 0 ≤ a i j) (hb : balanced a)
    (hH : 0 < H) (h0 : ∀ i j, 0 ≤ h i j) (hh : ∀ i j, h i j ≤ H)
    (hd : ∀ y, dirichlet (symmetricPart a) p (h y) y) :
    totalVariation (fun z => heat (rateLap (pairMass p) (pairFlow p a)) (4*H) x z) (pairMass p) < 1/4 := by
  let P := heat (rateLap p a) (4*H)
  have h1 := weighted_heat_tv_bound_unconditional p a h H x.1 hp hs ha hb hH h0 hh hd
  have h2 := weighted_heat_tv_bound_unconditional p a h H x.2 hp hs ha hb hH h0 hh hd
  have hS := physical_heat_stochastic p a hp ha hb (4*H) (by linarith)
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).le
  have htv := product_tv_le (fun z => P x.1 z) (fun z => P x.2 z) p p
    (hS.1 x.2) hp0 (hS.2.1 x.2) hs
  have he : (fun z => heat (rateLap (pairMass p) (pairFlow p a)) (4*H) x z) =
      fun z => P x.1 z.1 * P x.2 z.2 := by
    funext z
    exact independent_pair_heat_entry p a hp (4*H) x z
  rw [he]
  change totalVariation (fun z : ι×ι => P x.1 z.1 * P x.2 z.2)
    (fun z => p z.1 * p z.2) < 1/4
  change totalVariation (fun z => P x.1 z) p < 1/8 at h1
  change totalVariation (fun z => P x.2 z) p < 1/8 at h2
  linarith

end KiwiLean.S0001
