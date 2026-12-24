import KiwiLean.R398.PeelGauge

/-!
# An intrusion on the protected subdisk forces a fresh white arm

Discard the prefix up to the last contact with the exposed white
frontier. The remaining path consists of fresh white sites only.
Its final site is adjacent to a tile meeting the protected subdisk.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

theorem future_last {V W : Set Site} {ω : Config} {x : Site} (h : x ∈ future V W ω) :
    x ∈ W ∨ ∃ y, available V W y ∧ Walk (openSites ω ∩ V) y x := by
  obtain ⟨s,hs,_,path⟩ := h
  induction path with
  | refl => exact Or.inl hs
  | @tail a b _ edge ih =>
    rcases edge.2 with white|old
    · rcases ih with ha|⟨y,hy,sub⟩
      · exact Or.inr ⟨b,⟨white.2,a,ha,edge.1⟩,Walk.refl white⟩
      · exact Or.inr ⟨y,hy,sub.tail edge.1 white⟩
    · exact Or.inl old

namespace Gauge

variable {V W : Set Site} {ε : ℝ} (g : Gauge V W ε)

theorem far {x : Site} (hx : x ∈ V)
    (hit : ¬ Disjoint (g.chart.image (1-3*√ε)) (tile x)) :
    3*√ε ≤ g.coord x + ε := by
  obtain ⟨_,⟨z,hz,rfl⟩,mem⟩ := not_disjoint_iff.mp hit
  have inv := g.inverse z (ball_subset_ball (by linarith [sqrt_nonneg ε]) hz)
  have short := g.diameter x hx (g.chart.map z) mem (center x) (center_tile _)
  rw [inv] at short
  have cmp := dist_triangle z (g.project (center x)) g.tip
  rw [mem_ball,dist_zero_right] at hz
  have radius := norm_sub_norm_le g.tip z
  rw [g.unit,← dist_eq_norm,dist_comm] at radius
  unfold coord
  linarith only [radius,cmp,short,hz]

theorem forces_arm (ep : 0 < ε) (small : ε ≤ 1/100) :
    breach (g.chart.image (1-3*ε^(1/2:ℝ))) V W ⊆ arm V g.coord (2*ε) (√ε) := by
  rw [← sqrt_eq_rpow]
  rintro ω ⟨x,hx,hit,y,hy,e⟩
  have far := g.far hx hit
  have scale := short_scale ep small
  rcases future_last hy with old|⟨s,hs,path⟩
  · have near := g.near ⟨hx,y,old,e⟩
    exfalso
    linarith only [far,scale,near,ep]
  · have inc := (abs_le.mp (g.mesh y path.target_mem.2 x hx e)).2
    exact ⟨s,y,g.near hs,by linarith only [far,scale,inc,ep],path⟩

theorem breach_power {p : ℝ} (ep : 0 < ε) (small : ε ≤ 1/100) (pos : 0 < p) (gap : p < 1)
    (block : Blocked V g.coord (4*ε) (√ε) p) :
    (siteLaw critical).real (breach (g.chart.image (1-3*ε^(1/2:ℝ))) V W) ≤
      128^(2*ringExponent p)*ε^(ringExponent p) :=
  (measureReal_mono (g.forces_arm ep small)).trans (arm_power g.finite g.mesh ep small pos gap block)

end Gauge
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
