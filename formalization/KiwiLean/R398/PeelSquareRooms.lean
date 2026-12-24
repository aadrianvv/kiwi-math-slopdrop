import KiwiLean.R398.PeelSquarePhysical

/-!
# Fitting the RSW rooms inside the allowed conformal belt

Each box can use one fifteenth of the clearance. The normalized disk
estimate controls its projection relative to the remaining depth,
and hence relative to its distance from the tip.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Crosscut

variable {V : Set Site} (D : Pointed V)

theorem way_belt {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ)
    {n i : ℕ} (np : 0 < n) (hi : i ≤ 2*n) {x : Site}
    (near : dist (center x) (D.way h K n i) ≤ D.room h K n i/15) : x ∈ D.belt h := by
  let z := D.way h K n i
  let u := D.knots h K n i
  have inside := D.way_inside hp hs K np hi
  have dp := D.toDiskMap.clearance_pos inside
  have sub := clearance_ball V z
  have cmp := Banks.schwarz_close dp (D.back.1.mono sub)
    (fun _ hw => D.onto (sub hw)) near
  have room : 0 < D.room h K n i := dp
  have hx : center x ∈ tileRegion V := sub (mem_ball.mpr
    (near.trans_lt (by linarith only [room] : D.room h K n i/15 < D.room h K n i)))
  have inV : x ∈ V := by
    by_contra out
    exact tile_outside out (center_tile x) hx
  have b := D.knots_bounds hp hs K np hi
  have hu : u ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right];unfold u
    linarith only [b.1,mul_pos (buffer_pos K) hp]
  have proj : D.project (D.way h K n i) = u := D.left (ball_subset_closedBall hu)
  rw [proj] at cmp
  have le : 1-‖u‖ ≤ dist u D.d := by
    rw [dist_comm,dist_eq_norm,← D.unit]
    exact norm_sub_norm_le _ _
  have both := abs_le.mp ((abs_dist_sub_le (D.project (center x)) u D.d).trans cmp)
  have bd : dist u D.d ∈ Icc (35*h/24) (31*h/10) := b.2
  exact ⟨inV,by unfold coord;linarith only [both.1,le,bd.1],
    by unfold coord;linarith only [both.2,le,bd.2,hp]⟩

theorem way_box {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ)
    {n i : ℕ} (np : 0 < n) (hi : i ≤ 2*n) {c : Site} (close : dist (center c) (D.way h K n i) ≤ 1)
    {l : ℕ} (fit : 2*(l:ℝ)+1 ≤ D.room h K n i/15) : boxAround c l ⊆ D.belt h := by
  intro x hx
  apply D.way_belt hp hs K np hi
  exact (dist_triangle _ (center c) _).trans ((add_le_add (from_box hx) close).trans fit)

end Pointed

namespace Banks

def steps (d : ℝ) : ℕ := ⌊d/4000⌋₊

theorem steps_bounds {d : ℝ} (hd : 20000 ≤ d) :
    d/4800 ≤ (steps d:ℝ) ∧ (steps d:ℝ) ≤ d/4000 := by
  unfold steps
  have lo : 5 ≤ ⌊d/4000⌋₊ := Nat.le_floor (by norm_num;linarith only [hd])
  have low : (5:ℝ) ≤ (⌊d/4000⌋₊ : ℝ) := by exact_mod_cast lo
  exact ⟨by linarith only [low,Nat.lt_floor_add_one (d/4000)],
    Nat.floor_le (by linarith only [hd])⟩

theorem steps_pos {d : ℝ} (hd : 20000 ≤ d) : 0 < steps d := by
  have h : 0 < (steps d:ℝ) := by linarith only [hd,(steps_bounds hd).1]
  exact_mod_cast h

theorem circle_fit {d : ℝ} (hd : 20000 ≤ d) : 2*((40*steps d:ℕ):ℝ)+1 ≤ d/15 := by
  push_cast
  linarith only [hd,(steps_bounds hd).2]

theorem link_fit {d e : ℝ} (hd : 20000 ≤ d) (he : 20000 ≤ e)
    (lo : d/2 ≤ e) (hi : e ≤ 101*d/100) :
    let M := max (steps d) (steps e)
    M ≤ 4*steps d ∧ M ≤ 4*steps e ∧ 2*((100*M:ℕ):ℝ)+1 ≤ d/15 ∧
      2*(1+d/1000000+1) ≤ (M:ℝ) := by
  dsimp only
  obtain ⟨a,b⟩ := steps_bounds hd
  obtain ⟨c,f⟩ := steps_bounds he
  have up : ((max (steps d) (steps e):ℕ):ℝ) ≤ 101*d/400000 := by
    rw [Nat.cast_max,max_le_iff]
    constructor <;> linarith only [b,f,hi,hd]
  have down : d/4800 ≤ ((max (steps d) (steps e):ℕ):ℝ) := by
    rw [Nat.cast_max]
    exact a.trans (le_max_left _ _)
  refine ⟨?_,?_,?_,by linarith only [hd,down]⟩
  · exact_mod_cast (show ((max (steps d) (steps e):ℕ):ℝ) ≤ 4*(steps d:ℝ) by
      linarith only [hd,up,a])
  · exact_mod_cast (show ((max (steps d) (steps e):ℕ):ℝ) ≤ 4*(steps e:ℝ) by
      linarith only [hd,up,c,lo])
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hd,up]

end Banks
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
