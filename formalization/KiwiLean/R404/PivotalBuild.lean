import KiwiLean.R404.PivotalTile

/-! # A synchronized scan until the first angular or clock threshold -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

variable {U : Set Site}

structure Accuracy (U : Set Site) (ε C : ℝ) : Prop where
  fine : Fine ε C
  charts : DomainCharts
  tile : ∀ J : Scene U, J.view.state.clock ≤ log (radius U)/2 + 1/2 →
    ∃ r : ℝ, 0 < r ∧ Small r (mesh ε/100) ∧ J.chart.Mesh r ∧ 2*r ≤ C*mesh ε^3
  cardy : ∀ (J : Scene U) (Q R : Quad), J.marked Q R → PairNear Q R (1/8) →
    J.view.state.clock ≤ log (radius U)/2 + 1/2 → PairAccurate Q R (C*mesh ε^3)

def Complete (z : State) (Q R V : Quad) {ε C : ℝ} {M N : Set Site} {q r v : Quad}
    (T : Tree (@Scene.view U) M N q r) (S : Scan v) (_h : Accuracy U ε C) : Prop :=
  ∀ ω, Finished z Q R (T.result ω).1.view.state (T.first.final ω) (T.second.final ω)
      ε C (T.result ω).2 ∧ physical (T.result ω).1 (S.final ω) ∧
    ∀ i, Transport (mesh ε) (V.offsets i) ((S.final ω).offsets i + (T.result ω).2)
      (dt z (T.result ω).1.view.state)

set_option maxHeartbeats 800000 in
theorem Accuracy.build {ε C : ℝ} (h : Accuracy U ε C)
    {z : State} {Q R V : Quad} (start : Peel.Ready U z Q R ε C)
    (wide : ∀ i, 32*mesh ε ≤ distEnd (V.offsets i))
    (fuel : ℕ) {J : Scene U} {q r v : Quad} {w : ℝ}
    (pair : J.marked q r) (third : physical J v)
    (track : Track z Q R J.view.state q r (mesh ε) w)
    (marks : ∀ i, Transport (mesh ε) (V.offsets i) (v.offsets i+w) (dt z J.view.state))
    (le : J.view.sites.ncard ≤ fuel) :
    ∃ (T : Tree Scene.view J.view.sites J.view.white q r) (S : Scan v),
      (¬ Reached (mesh ε) w (dt z J.view.state) → T.queries) ∧ Complete z Q R V T S h := by
  induction fuel generalizing J q r v w with
  | zero =>
    have pos := (ncard_pos J.dom.1).mpr ⟨0,J.dom.2.1⟩
    change 0 < J.view.sites.ncard at pos
    omega
  | succ n ih =>
    have ok := track.clear h.fine start
    by_cases hit : Reached (mesh ε) w (dt z J.view.state)
    · exact ⟨.leaf J w,.done v,fun before => (before hit).elim,
        fun _ => ⟨⟨track,track.last hit,h.cardy J q r pair ok.close ok.early⟩,third,marks⟩⟩
    obtain ⟨d,dp,sm,diam,_⟩ := h.tile J ok.early
    have away (i : Fin 3) : 2*mesh ε ≤ distEnd (v.offsets i) := by
      have move := (marks i).far_motion (mesh_pos h.fine.pos) (wide i) track.time
      have bound : |v.offsets i-V.offsets i| ≤ (32*mesh ε)/2 := by
        rw [abs_le]
        constructor <;> linarith only [(abs_le.mp move).1,(abs_le.mp move).2,
          (abs_le.mp track.tip).1,(abs_le.mp track.tip).2,mesh_pos h.fine.pos]
      exact (by linarith only [mesh_pos h.fine.pos] : 2*mesh ε ≤ (32*mesh ε)/2).trans
        (half_dist (wide i) bound)
    have gap : 2*mesh ε ≤ 2*π-J.view.state.angle := by
      linarith only [ok.gap,h.fine.thin,h.fine.pos]
    obtain ⟨s⟩ := common_tile h.charts pair third ok.close gap away h.fine.tiny sm diam dp
    have children (c : Bool) :
        ∃ (T : Tree (@Scene.view U) (keep J.view.sites s.step.site)
          (advance J.view.white s.step.site c) (s.step.first c) (s.step.second c))
          (S : Scan (s.third c)), Complete z Q R V T S h := by
      have count : (s.step.next c).view.sites.ncard ≤ n := by
        rw [s.step.sites c]
        have strict := ncard_lt_ncard (Strategy.reduces s.step.legal)
          (show J.view.sites.Finite from J.dom.1)
        omega
      have further (i : Fin 3) : Transport (mesh ε) (V.offsets i)
          ((s.third c).offsets i+(w+(s.step.arc c).tip)) (dt z (s.step.next c).view.state) := by
        rw [show dt z (s.step.next c).view.state =
          dt z J.view.state + dt J.view.state (s.step.next c).view.state by unfold dt; ring,
          show (s.third c).offsets i+(w+(s.step.arc c).tip) =
            (s.third c).offsets i+(s.step.arc c).tip+w by ring]
        exact (marks i).next ((s.step.arc c).rebase abs_one (s.move c i) h.fine.tiny
          (not_reached hit).1)
      obtain ⟨T,S,_,done⟩ := ih (s.step.valid c) (s.valid c)
        (track.next hit h.fine.tiny s.step c) further count
      rw [← s.step.sites c,← s.step.white c]
      exact ⟨T,S,done⟩
    choose rest extra done using children
    refine ⟨.ask s.step.site s.step.legal s.step.first s.step.second s.step.revealQ
      s.step.revealR rest,.ask s.step.site s.third s.reveal extra,fun _ => trivial,?_⟩
    intro ω
    exact done (ω s.step.site) ω

#print axioms Accuracy.build
end KiwiLean.R404.Triangular.PivotalAngle
