import KiwiLean.R398.PeelQuadReveal

/-!
# Concrete exploration states

The states are all correctly painted finite subdomains, in their true
conformal clocks. For any two marked quadrilaterals the same tile can
be revealed, and both outcomes preserve all scene invariants.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Scene (U : Set Site) where
  sites : Set Site
  white : Set Site
  width : ℝ
  finite : U.Finite
  sub : sites ⊆ U
  dom : Domain sites
  chart : Pointed sites
  paint : Painting chart white width

namespace Scene

variable {U : Set Site} (J : Scene U)

def view : Frame where
  sites := J.sites
  white := J.white
  state := {
    angle := 2*π-J.width
    clock := log (radius U) - log (radius J.sites)
    range := ⟨sub_nonneg.mpr J.paint.range.2,sub_le_self _ J.paint.range.1.le⟩
    elapsed := by
      obtain ⟨R,b⟩ := tileRegion_bound J.finite
      exact sub_nonneg.mpr (log_le_log J.chart.toDiskMap.pos
        (crad_mono J.chart.toDiskMap.origin (tileRegion_mono J.sub) b))
  }

theorem sound : J.view.Sound U := ⟨J.dom.2.1,J.chart.toDiskMap.pos,rfl⟩

theorem first (charts : DomainCharts) (dom : Domain U) :
    ∃ J : Scene U, J.view.sites = U ∧ J.view.white = Uᶜ ∧ J.view.state = initial := by
  obtain ⟨M⟩ := charts _ dom
  let D : Pointed U := ⟨M,1,norm_one⟩
  obtain ⟨s,_,corner,_⟩ := D.corner_near dom 0
  have tip : Corner ((D.repoint s).edge 0) := by rwa [D.repoint_edge,add_zero]
  let J : Scene U := ⟨U,Uᶜ,2*π,dom.1,Subset.rfl,dom,D.repoint s,Painting.initial _ tip⟩
  refine ⟨J,rfl,rfl,?_⟩
  simp [J,view,initial]

def marked (Q R : Quad) := ∃ a b : Triple, Tagged J.chart a ∧ Tagged J.chart b ∧
  Q = J.chart.quad J.dom a ∧ R = J.chart.quad J.dom b

theorem marks {Q R : Quad} (m : J.marked Q R) :
    Q.sites = J.view.sites ∧ R.sites = J.view.sites := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := m
  exact ⟨rfl,rfl⟩

theorem select {r : ℝ} (m : J.chart.Mesh r) (rp : 0 < r) (tiny : r ≤ 1/100) :
    ∃ Q R, J.marked Q R ∧ J.chart.Pins Q.offsets Cardy.regular ∧ J.chart.Pins R.offsets skew := by
  obtain ⟨a,b,t,u,A,B⟩ := J.chart.choose_pair J.dom m rp tiny
  exact ⟨_,_,⟨a,b,t,u,rfl,rfl⟩,A,B⟩

variable {p : Site} {G : Gap J.chart p} (S : Splice G)

def next (keep_dom : Domain (keep J.sites p)) (wide : S.u < J.width)
    (c : Bool) : Scene U where
  sites := keep J.sites p
  white := advance J.white p c
  width := S.width c J.width
  finite := J.finite
  sub := kept_sub.trans J.sub
  dom := keep_dom
  chart := G.next c
  paint := J.paint.update S wide c

def step (keep_dom : Domain (keep J.sites p)) (wide : S.u < J.width)
    (legal : available J.sites J.white p) {y : Site} (e : Exposed J.sites p y)
    (touch : J.chart.offset (middle p y) ≤ 2*S.r)
    {a b : Triple} (A : Tagged J.chart a) (B : Tagged J.chart b)
    (reg : ‖a-Cardy.regular‖ ≤ 1/8) (sk : ‖b-skew‖ ≤ 1/8) :
    PhysicalStep view chart marked J (J.chart.quad J.dom a) (J.chart.quad J.dom b) where
  site := p
  legal := legal
  next := J.next S keep_dom wide
  first c := (G.next c).quad keep_dom (S.move_marks c a)
  second c := (G.next c).quad keep_dom (S.move_marks c b)
  white _ := rfl
  revealQ c := S.reveal c keep_dom (central_near regular_central reg) e touch
  revealR c := S.reveal c keep_dom (central_near skew_central sk) e touch
  valid c := ⟨S.move_marks c a,S.move_marks c b,
    S.tags c A (central_near regular_central reg),S.tags c B (central_near skew_central sk),rfl,rfl⟩
  change := S.exchange
  other c := S.mark_order c wide (central_near regular_central reg 0) (first_low reg)
  reg c := S.marks_survive c (central_near regular_central reg)
  sk c := S.marks_survive c (central_near skew_central sk)

theorem reveal (charts : DomainCharts) {r h : ℝ} (mesh : J.chart.Mesh r) (rp : 0 < r)
    (sm : Small r h) (wide : 32*r ≤ J.width) {Q R : Quad} (m : J.marked Q R)
    (near : PairNear Q R (1/8)) : Nonempty (PhysicalStep view chart marked J Q R) := by
  obtain ⟨a,b,A,B,rfl,rfl⟩ := m
  have tiny := sm.le.trans sm.tiny
  obtain ⟨s,touch⟩ := Side.forward J.paint.tip mesh tiny
  have ne := s.nonzero mesh tiny
  have border : ∃ y ∉ J.sites, adjacent s.x y := ⟨s.y,s.outside,s.adj⟩
  obtain ⟨g⟩ := Gap.exists_gap charts J.chart J.dom s.inside s.start ne border
  obtain ⟨splice,eq⟩ := g.splice mesh rp.le sm
  have legal := J.paint.legal s (by linarith only [touch,wide,rp])
  have room : splice.u < J.width := by linarith only [splice.old_left,wide,eq,rp]
  exact ⟨J.step splice (kept_domain J.dom s.inside ne border) room legal
    (y := s.y) ⟨s.inside,s.outside,s.adj⟩ (by rwa [eq]) A B near.reg near.sk⟩

end Scene
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
