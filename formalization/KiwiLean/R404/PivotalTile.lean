import KiwiLean.R404.PivotalReveal

/-! # A common physical tile for all three quadrilaterals -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

variable {U : Set Site}

def physical (J : Scene U) (V : Quad) : Prop :=
  ∃ a : Triple, Tagged J.chart a ∧ V = J.chart.quad J.dom a

theorem physical.sites {J : Scene U} {V : Quad} (marked : physical J V) :
    J.view.sites = V.sites := by
  obtain ⟨_,_,rfl⟩ := marked
  rfl

structure Three (J : Scene U) (Q R V : Quad) (u : ℝ) where
  step : Turn Scene.view Scene.marked J Q R u
  third : Bool → Quad
  reveal : ∀ c, Reveal V (third c) step.site c
  valid : ∀ c, physical (step.next c) (third c)
  move : ∀ c i, (step.arc c).carries 1 (V.offsets i) ((third c).offsets i + (step.arc c).tip)

set_option maxHeartbeats 600000 in
theorem common_tile (charts : DomainCharts) {J : Scene U} {Q R V : Quad} {u r : ℝ}
    (pair : J.marked Q R) (third : physical J V) (near : PairNear Q R (1/8))
    (gap : 2*u ≤ 2*π-J.view.state.angle) (away : ∀ i, 2*u ≤ distEnd (V.offsets i))
    (tiny : u ≤ 1/100) (sm : Small r (u/100)) (mesh : J.chart.Mesh r) (rp : 0 < r) :
    Nonempty (Three J Q R V u) := by
  obtain ⟨a,b,A,B,rfl,rfl⟩ := pair
  obtain ⟨d,D,rfl⟩ := third
  have short : r ≤ 1/100 := sm.le.trans sm.tiny
  have wide : 32*r ≤ J.width := by
    change 2*u ≤ 2*π-(2*π-J.width) at gap
    linarith only [gap,sm.le,rp]
  obtain ⟨s,touch⟩ := Side.forward J.paint.tip mesh short
  have ne := s.nonzero mesh short
  have border : ∃ y ∉ J.sites, adjacent s.x y := ⟨s.y,s.outside,s.adj⟩
  obtain ⟨g⟩ := Gap.exists_gap charts J.chart J.dom s.inside s.start ne border
  obtain ⟨S,eq⟩ := g.splice mesh rp.le sm
  have legal := J.paint.legal s (by linarith only [touch,wide,rp])
  have room : S.u < J.width := by linarith only [S.old_left,wide,eq,rp]
  have dom := kept_domain J.dom s.inside ne border
  have e : Exposed J.sites s.x s.y := ⟨s.inside,s.outside,s.adj⟩
  have hit : J.chart.offset (middle s.x s.y) ≤ 2*S.r := by rwa [eq]
  have ok : intact S d := by
    intro i
    exact (by linarith only [eq,rp,sm.le] : 2*S.r < 2*u).trans_le (away i)
  let step := J.step S dom room legal e hit A B near.reg near.sk
  let tile := step.tileStep Scene.sound rp.le sm mesh tiny near gap
  let T := tile.turn tiny
  refine ⟨T,fun c => (g.next c).quad dom (S.move_marks c d),
    fun c => reveal S c dom ok e hit,fun c => ⟨_,tags S c D ok,rfl⟩,?_⟩
  intro c i
  apply (tile.change c).forwards tiny
  have same := S.carry_same c (inside S ok i)
  have range := Ioo_subset_Icc_self (S.carry_range c (inside S ok i))
  exact auxiliary (step.zoom Scene.sound rp.le sm mesh c) (away i) range same

#print axioms common_tile
end KiwiLean.R404.Triangular.PivotalAngle
