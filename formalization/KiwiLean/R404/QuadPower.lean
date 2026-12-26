import KiwiLean.R404.QuadWide

/-! After integration, the resulting estimate is uniform over
the domain and normalization. Only the four angular gaps and
the conformal radius enter. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

theorem wide_midpoint : ∃ K β M : ℝ, 0 < K ∧ 0 < β ∧
    ∀ {V : Set Site} (dom : Domain V) (D : Pointed V), M ≤ radius V →
      ∀ z : Triple, MidMarks D z → Wide z →
        |(midQuad D dom z).prob - Phi z| ≤ K * radius V ^ (-β) := by
  obtain ⟨ξ,A,M,xp,xs,ap,get⟩ := local_control
  obtain ⟨R,large⟩ := eventually_atTop.mp (eventually_budget xp xs)
  obtain ⟨K,β,kp,pos,estimate⟩ := comparison_power
    (inset_pos xp) (half_lt_self (side_pos xp)) (inner_pos xp)
    (show 0 < 160*A+4*(10*A)+4*A by positivity)
    (show 0 ≤ 160*A+4*(10*A)+1 by positivity)
  refine ⟨K,β,max M R,kp,pos,?_⟩
  intro V dom D hi z mids w
  obtain ⟨le,top⟩ := max_le_iff.mp hi
  have q := large _ top
  obtain ⟨F,f,closed,ctrl⟩ := get dom D le z mids w
  obtain ⟨P,p⟩ := closed.integrate dom
  have c := p.cells dom D q ctrl ap.le
  exact estimate z _ _ _ w q.one (c.comparison q (by positivity) (by positivity) ap.le f w mids)

structure Spaced (z : Triple) : Prop where
  start : 1/2 < z 0
  next : z 0 + 1/2 < z 1
  last : z 1 + 1/2 < z 2
  endpt : z 2 + 1/2 < 2*π

theorem Spaced.wide {z : Triple} (w : Spaced z) : Wide z :=
  ⟨w.start.le,w.next.le,w.last.le,w.endpt.le⟩

theorem Spaced.around {z : Triple} (w : Spaced z) : ∀ᶠ u in 𝓝 z, Wide u := by
  have c (i : Fin 3) : Tendsto (fun u : Triple => u i) (𝓝 z) (𝓝 (z i)) :=
    (continuous_apply i).tendsto z
  filter_upwards [(c 0).eventually (lt_mem_nhds w.start),
    ((c 0).add_const (1/2)).eventually_lt (c 1) w.next,
    ((c 1).add_const (1/2)).eventually_lt (c 2) w.last,
    ((c 2).add_const (1/2)).eventually (gt_mem_nhds w.endpt)] with u a b c d
  exact ⟨a.le,b.le,c.le,d.le⟩

#print axioms wide_midpoint

end
end KiwiLean.R404.Triangular.QuadLimit
