import KiwiLean.R398.PeelCutAnchor

/-!
# Physical anchor ground and the separation of scales

The ordinary clearance to the complement gives a lattice site near
the anchor, an outside site within d+1, and all sites within d−2
inside. For h at least m^(−1/2048) the physical clearance tends
uniformly to infinity even at the small fixed depth εh.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

open Crosscut

theorem site_near (z : ℂ) : ∃ c : Site, dist (center c) z ≤ 1 := by
  obtain ⟨c,hit⟩ := tile_near z
  exact ⟨c,by rw [dist_comm];exact tile_bound hit⟩

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

include D in
theorem ground {z : ℂ} {d : ℝ} (depth : d = clearance V z) :
    ∃ c : Site, dist (center c) z ≤ 1 ∧
      (∀ s : Site, dist (center s) z ≤ d-2 → s ∈ V) ∧
      ∃ s ∉ V, dist (center s) z ≤ d+1 := by
  obtain ⟨c,hc⟩ := site_near z
  refine ⟨c,hc,?_,?_⟩
  · intro s hs
    by_contra off
    have le : dist (center s) z < clearance V z := by linarith only [hs,depth]
    exact tile_outside off (center_tile s) (clearance_ball V z (mem_ball.mpr le))
  · obtain ⟨b,out,eq⟩ := D.nearest_outside z
    have hit : b ∈ unionTiles Vᶜ := by rwa [← outside_tiles]
    obtain ⟨s,hs,hb⟩ := mem_union.mp hit
    refine ⟨s,hs,?_⟩
    rw [dist_comm]
    exact (dist_triangle z b (center s)).trans (by linarith only [depth,eq,tile_bound hb])

end DiskMap

namespace Crosscut

def exponent : ℝ := 1/2048

theorem exponent_pos : 0 < exponent := by norm_num [exponent]

theorem growth {m ε h : ℝ} (mp : 0 < m) (ep : 0 < ε) (low : m ^ (-exponent) ≤ h) :
    ε^(1024:ℝ)/1024 * m^((1:ℝ)/2) ≤ m/1024 * (ε*h)^(1024:ℝ) := by
  have cmp := rpow_le_rpow (mul_nonneg ep.le (rpow_nonneg mp.le _))
    (mul_le_mul_of_nonneg_left low ep.le) (by norm_num : (0:ℝ) ≤ 1024)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cmp (by positivity))
  rw [mul_rpow ep.le (rpow_nonneg mp.le _),← rpow_mul mp.le,
    show -exponent * 1024 = -((1:ℝ)/2) by norm_num [exponent],rpow_neg mp.le]
  have sq : (m^((1:ℝ)/2))^2 = m := by
    rw [← rpow_mul_natCast mp.le];norm_num
  have pos := rpow_pos_of_pos mp ((1:ℝ)/2)
  field_simp
  rw [sq]

theorem eventually_deep (K : ℕ) (D₀ : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ {V : Set Site} (D : DiskMap V), m = radius V →
      ∀ {b : ℂ}, ‖b‖ = 1 → ∀ {h : ℝ}, m^(-exponent) ≤ h → h ≤ 1 →
        D₀ ≤ clearance V (D.map (anchor b h K)) := by
  have co : 0 < (buffer K)^(1024:ℝ)/1024 :=
    div_pos (rpow_pos_of_pos (buffer_pos K) _) (by norm_num)
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
    (eventually_ge_atTop (D₀ / ((buffer K)^(1024:ℝ)/1024)))] with m big
  intro V D eq b unit h low high
  subst m
  have start := (div_le_iff₀' co).mp big
  exact start.trans ((growth D.pos (buffer_pos K) low).trans
    (D.anchor_clearance unit ((rpow_pos_of_pos D.pos _).trans_le low) high K))

end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
