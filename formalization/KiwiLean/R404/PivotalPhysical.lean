import KiwiLean.R404.PivotalBuild

/-! # The uniform pivotal scan on physical domains

Only the two fixed windows of the marked Cardy theorem enter. The
pivotal quadrilateral itself may have gaps tending to zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology

def MarkedQuad (Q : Quad) : Prop :=
  ∃ (U : Set Site) (dom : Domain U) (D : Pointed U) (a : Triple),
    Corner (D.edge 0) ∧ Tagged D a ∧ Q = D.quad dom a

theorem physical.marked {U : Set Site} {J : Scene U} {V : Quad} (marked : physical J V) :
    MarkedQuad V := by
  obtain ⟨a,t,e⟩ := marked
  exact ⟨_,J.dom,J.chart,a,J.paint.tip,t,e⟩

private theorem of_scale (charts : DomainCharts)
    {A B β γ L ε R : ℝ} {U : Set Site} (ap : 0 < A) (Bp : 0 < B) (ab : A ≤ B)
    (gb : γ ≤ β) (tc : tileConstant ≤ B) (hc : γ ≤ holder)
    (test : ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), Corner (D.edge 0) →
      L ≤ radius V → ∀ a : Triple, Tagged D a →
      (‖a-Cardy.regular‖ ≤ 1/8 ∨ ‖a-skew‖ ≤ 1/8) →
      |(D.quad dom a).prob - Phi a| ≤ localError A β V)
    (window : Scale ε R B γ (max L 1)) (r : radius U = R) :
    Accuracy U ε 1 := by
  have ok (J : Scene U) (early : J.view.state.clock ≤ log (radius U)/2 + 1/2) :
      max L 1 ≤ radius J.sites ∧ Small (localError B γ J.sites) (mesh ε/100) :=
    window.early (X := J.view) (D := U) r.symm J.sound early
  refine ⟨window.fine,charts,?_,?_⟩
  · intro J early
    obtain ⟨le,tiny⟩ := ok J early
    exact ⟨localError B γ J.sites,mul_pos Bp (rpow_pos_of_pos J.sound.pos (-γ)),tiny,
      J.chart_mesh tc hc ((max_le_iff.mp le).2),
      (cubic tiny).trans_eq (one_mul _).symm⟩
  intro J Q R' marked near early
  obtain ⟨a,b,t,u,rfl,rfl⟩ := marked
  obtain ⟨le,tiny⟩ := ok J early
  have cmp : localError A β J.sites ≤ 1*mesh ε^3 := by
    have low := error_mono (V := J.sites) (max_le_iff.mp le).2 ap ab
      gb
    have pos : 0 < localError B γ J.sites :=
      mul_pos Bp (rpow_pos_of_pos J.sound.pos (-γ))
    change localError A β J.sites ≤ localError B γ J.sites at low
    linarith only [cubic tiny,low,pos]
  have estimate := test J.sites J.dom J.chart J.paint.tip (max_le_iff.mp le).1
  exact ⟨(estimate a t (Or.inl near.reg)).trans cmp,(estimate b u (Or.inr near.sk)).trans cmp⟩

theorem accuracy_window (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ R : ℝ in atTop, ∀ U : Set Site, radius U = R →
      Accuracy U (R^(-q)) 1 := by
  obtain ⟨A,β,L,ap,bp,test⟩ := cardy
  let B := max A tileConstant
  let γ := min β holder
  have Bp : 0 < B := ap.trans_le (le_max_left _ _)
  have gp : 0 < γ := lt_min bp holder_pos
  refine ⟨γ/120,div_pos gp (by norm_num),?_⟩
  filter_upwards [scale_eventually Bp gp (max L 1)] with R window
  intro U r
  exact of_scale charts ap Bp (le_max_left _ _) (min_le_left _ _)
    (le_max_right _ _) (min_le_right _ _) test window r

theorem physical_scan {Q : Quad} {ε C : ℝ} (marked : MarkedQuad Q)
    (large : 1 < radius Q.sites) (h : Accuracy Q.sites ε C)
    (wide : ∀ i, 32*mesh ε ≤ distEnd (Q.offsets i)) :
    ∃ S : Scan Q, Nonempty (Parallel S ε C) ∧ ∀ ω, MarkedQuad (S.final ω) := by
  obtain ⟨U,dom,D,a,corner,tag,rfl⟩ := marked
  change Accuracy U ε C at h
  change 1 < radius U at large
  let J : Scene U := ⟨U,Uᶜ,2*π,dom.1,Subset.rfl,dom,D,Painting.initial D corner⟩
  have early : J.view.state.clock < log (radius U)/2 := by
    simpa [J,Scene.view] using half_pos (log_pos large)
  have gap : ε < 2*π-J.view.state.angle := by
    simp only [J,Scene.view,sub_self,sub_zero]
    linarith only [h.fine.small,two_le_pi]
  obtain ⟨r,rp,sm,m,b⟩ := h.tile J (by linarith)
  have tiny := sm.le.trans sm.tiny
  obtain ⟨Q,R,pair,x,y⟩ := J.select m rp tiny
  have close : PairNear Q R (C*mesh ε^3) :=
    ⟨(J.chart.pins_near m rp tiny x regular_central).trans b,
      (J.chart.pins_near m rp tiny y skew_central).trans b⟩
  have ready : Peel.Ready U J.view.state Q R ε C := ⟨early,gap,close⟩
  have up := mesh_pos h.fine.pos
  have start := Track.start up J.view.state Q R
  have third : physical J (D.quad dom a) := ⟨a,tag,rfl⟩
  obtain ⟨T,S,ask,done⟩ := h.build ready wide _ pair third start
    (by intro i; rw [add_zero,dt,sub_self]; exact .start) le_rfl
  have ok := start.clear h.fine ready
  have acc := h.cardy J Q R pair ok.close ok.early
  obtain ⟨q,s⟩ := J.marks pair
  let seg : Segment Scene.view J ε C :=
    ⟨Q,R,q,s,T,ask (not_reached_zero up _),gap.le,
      fun ω => (done ω).1.exit,fun ω => (done ω).1.track.other,
      ⟨close.reg,acc.reg,fun ω => (done ω).1.track.reg,fun ω => (done ω).1.accurate.reg⟩,
      ⟨close.sk,acc.sk,fun ω => (done ω).1.track.sk,fun ω => (done ω).1.accurate.sk⟩⟩
  refine ⟨S,⟨Scene U,Scene.view,J,seg,rfl,fun ω => (done ω).2.1.sites,?_,
    fun ω => (done ω).2.2⟩,fun ω => (done ω).2.1.marked⟩
  intro ω
  change dt J.view.state (T.result ω).1.view.state =
    log (radius U) - log (radius (S.final ω).sites)
  rw [dt,J.sound.clock,(T.result ω).1.sound.clock,(done ω).2.1.sites]
  change _ - (log (radius U)-log (radius U)) = _
  ring

#print axioms accuracy_window
#print axioms physical_scan
end KiwiLean.R404.Triangular.PivotalAngle
