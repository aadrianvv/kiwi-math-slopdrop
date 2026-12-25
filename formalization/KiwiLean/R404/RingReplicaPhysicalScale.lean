import KiwiLean.R404.RingReplicaCoreRadius
/-! # Both physical inclusions imply the target's actual conformal radius window, with the original scale
No disk-model assumption or angular-parameter averaging. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
theorem replica_radius_sandwich {V W:Set Site} (D:DiskMap V) {c l u B:ℝ} (cp:0<c)
    (lp:0<l) (lu:l≤u) (u1:u≤1)
    (inner:dilate c (conformalCore D l) ⊆ tileRegion W)
    (outer:tileRegion W ⊆ dilate c (conformalCore D u))
    (bound:conformalCore D u ⊆closedBall (0:ℂ) B) :
    c*(l*radius V)≤radius W ∧ radius W≤c*(u*radius V) := by
  have core (v:ℝ) (hv:0<v):0∈conformalCore D v:=⟨0,mem_ball_self hv,D.zero⟩
  have dl0:0∈dilate c (conformalCore D l):=⟨0,core l lp,mul_zero _⟩
  have li:conformalCore D l⊆conformalCore D u:=image_mono (ball_subset_ball lu)
  have bd:=dilate_bound cp bound
  have lbd:=li.trans bound
  have low:=crad_mono dl0 inner (outer.trans bd)
  have high:=crad_mono (inner dl0) outer bd
  rw [crad_scale (core l lp) cp lbd,conformal_core_radius D lp (lu.trans u1)] at low
  rw [crad_scale (core u (lp.trans_le lu)) cp bound,conformal_core_radius D (lp.trans_le lu) u1] at high
  exact ⟨low,high⟩
#print axioms replica_radius_sandwich
end KiwiLean.R398.Arm.Transform.Stop.Peel
