import KiwiLean.R398.PeelTrack

/-!
# No premature stop during a block

For every partial prefix the remaining white arc has length at least
ε/2 and the clock is inside the local regime. Each auxiliary triple
also stays in its own fixed neighborhood. These checks justify each
new single-tile query before the exit threshold is reached.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

theorem triple_clear {ε C w t : ℝ} {a b p : Triple}
    (fine : Fine ε C) (central : Central p) (near : ‖a-p‖ ≤ C*mesh ε^3)
    (tip : |w| ≤ 2*mesh ε) (time : t ≤ 2*mesh ε^2)
    (marks : ∀ k, Transport (mesh ε) (a k) (b k+w) t) :
    ‖b-p‖ ≤ 1/8 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)).mpr
  intro k
  have cmp : |a k - p k| ≤ 1/16 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (a-p) k).trans (near.trans fine.accurate)
  have sep := half_dist (central k) (cmp.trans (by norm_num : (1:ℝ)/16 ≤ 1/2))
  have dist : 32*mesh ε ≤ distEnd (a k) := by linarith only [sep,fine.tiny]
  obtain ⟨l,r⟩ := abs_le.mp ((marks k).far_motion (mesh_pos fine.pos) dist time)
  obtain ⟨x,y⟩ := abs_le.mp cmp
  obtain ⟨u,v⟩ := abs_le.mp tip
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [l,r,x,y,u,v,fine.tiny]

structure Ready (U : Set Site) (z : State) (Q R : Quad) (ε C : ℝ) : Prop where
  early : z.clock < log (radius U)/2
  gap : ε < 2*π-z.angle
  close : PairNear Q R (C*mesh ε^3)

structure Clear (U : Set Site) (y : State) (q r : Quad) (ε : ℝ) : Prop where
  early : y.clock ≤ log (radius U)/2 + 1/2
  gap : ε/2 ≤ 2*π-y.angle
  close : PairNear q r (1/8)

theorem Track.clear {U : Set Site} {z y : State} {Q R q r : Quad} {ε C w : ℝ}
    (h : Track z Q R y q r (mesh ε) w) (fine : Fine ε C) (ready : Ready U z Q R ε C) :
    Clear U y q r ε := by
  have up := mesh_pos fine.pos
  have wide : 32*mesh ε ≤ 2*π-z.angle := by linarith only [up,fine.thin,ready.gap]
  have mot := h.other.motion up fine.tiny h.time z.range.1 wide
  refine ⟨?_,?_,triple_clear fine regular_central ready.close.reg h.tip h.time h.reg,
    triple_clear fine skew_central ready.close.sk h.tip h.time h.sk⟩
  · have step := h.time
    unfold dt at step
    linarith only [ready.early,step,pow_le_pow_left₀ up.le fine.tiny 2]
  · linarith only [(abs_le.mp mot).2,(abs_le.mp h.tip).2,ready.gap,fine.thin]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
