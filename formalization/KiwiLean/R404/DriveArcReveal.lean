import KiwiLean.R404.DriveArcPair

/-! A physical reveal with a common driver and several transported
endpoints, up to the loss of its last tile of angular clearance. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Boundary
namespace Pair
variable {ι : Type} {U : Set Site} (J : Pair ι U)
    {p : Site} {G : Gap J.main.chart p} (S : Splice G)

def step (dom : Domain (keep J.main.sites p)) (room : S.u < J.main.width)
    (legal : available J.main.sites J.main.white p) {y : Site}
    (e : Exposed J.main.sites p y) (touch : J.main.chart.offset (middle p y) ≤ 2*S.r)
    {a b : Triple} (A : Tagged J.main.chart a) (B : Tagged J.main.chart b)
    (reg : ‖a-Cardy.regular‖ ≤ 1/8) (sk : ‖b-skew‖ ≤ 1/8) :
    PhysicalStep view chart marked J (J.main.chart.quad J.main.dom a)
      (J.main.chart.quad J.main.dom b) :=
  let t := J.main.step S dom room legal e touch A B reg sk
  ⟨p,legal,J.next S dom room,t.first,t.second,t.white,t.revealQ,t.revealR,
    t.valid,t.change,t.other,t.reg,t.sk⟩

def updates {Q R : Quad} (t : PhysicalStep view chart marked J Q R) (r : ℝ) :=
  ∀ j, 2*r < (J.mark j).width →
  (∀ c, MarkOrder J.chart (chart (t.next c)) t.site (J.mark j).angle
    (mark (t.next c) j).angle ((t.first c).offsets 0)) ∧
  ∀ ω : Config, (mark (t.next (ω t.site)) j).body ω = (J.mark j).body ω

theorem reveal (charts : DomainCharts) {r h : ℝ} (mesh : J.main.chart.Mesh r) (rp : 0 < r)
    (sm : Small r h) (wide : 32*r ≤ J.main.width) {Q R : Quad} (m : J.marked Q R)
    (near : PairNear Q R (1/8)) : ∃ t : PhysicalStep view chart marked J Q R, J.updates t r := by
  obtain ⟨a,b,A,B,rfl,rfl⟩ := m
  have tiny := sm.le.trans sm.tiny
  obtain ⟨s,touch⟩ := Side.forward J.main.paint.tip mesh tiny
  have ne := s.nonzero mesh tiny
  have border : ∃ y ∉ J.main.sites, adjacent s.x y := ⟨s.y,s.outside,s.adj⟩
  obtain ⟨g⟩ := Gap.exists_gap charts J.main.chart J.main.dom s.inside s.start ne border
  obtain ⟨splice,eq⟩ := g.splice mesh rp.le sm
  have legal := J.main.paint.legal s (by linarith only [touch,wide,rp])
  have room : splice.u < J.main.width := by linarith only [splice.old_left,wide,eq,rp]
  have dom := kept_domain J.main.dom s.inside ne border
  have exp : Exposed J.main.sites s.x s.y := ⟨s.inside,s.outside,s.adj⟩
  have close : J.main.chart.offset (middle s.x s.y) ≤ 2*splice.r := by rwa [eq]
  refine ⟨J.step splice dom room legal exp close A B near.reg near.sk,?_⟩
  intro j long
  rw [← eq] at long
  refine ⟨?_,J.kept splice dom room j exp close long⟩
  intro c
  have avail : splice.u < (J.aux j).width := splice.old_left.trans_lt long
  change MarkOrder J.main.chart (g.next c) s.x (J.aux j).angle
    ((J.next splice dom room c).aux j).angle (splice.carry c (a 0))
  simp only [next,update_wide J splice j _ _ avail]
  exact (J.aux j).order splice avail c (central_near regular_central near.reg 0) (first_low near.reg)

end Pair
#print axioms Pair.reveal

end Shadow

end
end KiwiLean.R404.Triangular.Drive
