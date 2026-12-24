import KiwiLean.R398.PeelSquareGrid

/-!
# Transporting the grid to the physical domain

The logarithmic chart estimate bounds each physical step relative to
the current clearance. The clearance itself is 1-Lipschitz. Thus all
anchors are safely above the lattice scale once just the first one
is sufficiently deep.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Crosscut

variable {V : Set Site} (D : Pointed V)

def way (h : ℝ) (K n i : ℕ) := D.map (D.knots h K n i)

def room (h : ℝ) (K n i : ℕ) := clearance V (D.way h K n i)

theorem way_inside {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ)
    {n i : ℕ} (np : 0 < n) (hi : i ≤ 2*n) : D.way h K n i ∈ tileRegion V := by
  apply D.into
  rw [mem_ball,dist_zero_right]
  linarith only [(D.knots_bounds hp hs K np hi).1,mul_pos (buffer_pos K) hp]

theorem way_step {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ}
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ)) {i : ℕ} (hi : i < 2*n) :
    dist (D.way h K n (i+1)) (D.way h K n i) ≤ D.room h K n i / 1000000 := by
  have cmp := D.knots_step hp hs np fine hi
  have pos := mul_pos (buffer_pos K) hp
  have bound : 4096/(buffer K*h) * dist (D.knots h K n (i+1)) (D.knots h K n i) ≤
      1/1000000 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [cmp,pos]
  have dp := D.toDiskMap.clearance_pos (D.way_inside hp hs K np hi.le)
  exact (D.toDiskMap.map_relative pos (D.knots_bounds hp hs K np hi.le).1
    (v := D.knots h K n (i+1)) (by linarith only [pos,cmp])).trans
    ((mul_le_mul_of_nonneg_right bound dp.le).trans_eq (by unfold room;ring))

theorem room_step {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ}
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ)) {i : ℕ} (hi : i < 2*n) :
    D.room h K n i / 2 ≤ D.room h K n (i+1) ∧
    D.room h K n (i+1) ≤ 101 * D.room h K n i / 100 := by
  have step := D.way_step hp hs np fine hi
  have lower : D.room h K n i ≤ D.room h K n (i+1) +
      dist (D.way h K n i) (D.way h K n (i+1)) := infDist_le_infDist_add_dist
  have upper : D.room h K n (i+1) ≤ D.room h K n i +
      dist (D.way h K n (i+1)) (D.way h K n i) := infDist_le_infDist_add_dist
  rw [dist_comm] at lower
  constructor <;> linarith only [step,lower,upper,dist_nonneg (x := D.way h K n (i+1))
    (y := D.way h K n i)]

theorem room_large {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ}
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ))
    (start : 20000 * 2^(2*n) ≤ D.room h K n 0) {i : ℕ} (hi : i ≤ 2*n) :
    20000 ≤ D.room h K n i := by
  have induction_claim (j : ℕ) (hj : j ≤ 2*n) :
      20000 * 2^(2*n-j) ≤ D.room h K n j := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have old := ih (by omega)
      rw [show 2*n-j = 2*n-(j+1)+1 by omega,pow_succ] at old
      exact le_trans (by linarith only [old]) (D.room_step hp hs np fine hj).1
  exact le_trans (by linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 2*n-i)])
    (induction_claim i hi)

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
