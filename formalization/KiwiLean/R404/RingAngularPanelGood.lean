import KiwiLean.R404.RingActualPortBrackets
import KiwiLean.R404.RingFinitePanelSandwich
/-! # A single good set for arbitrary nearby angle perturbations on one physical board -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.RingTransfer KiwiLean.R404.Triangular.RimRead
theorem angular_panel_good {V : Set Site} (D : Pointed V) (dom : Domain V)
    (C : Set Site) (a : Triple) {d h ep : ℝ} (dp : 0≤d) (dh : 2*d≤h) (eps : 0<ep)
    (prices : let b := expandAngles a d; let Q := D.quad dom b
      ∀ i, |(siteLaw critical).real (portEvents Q C Q.source Q.target i) -
        (siteLaw critical).real (portEvents Q C (D.openArcBank h (b 0-h)) (D.openArcBank (b 1+h) (b 2-h)) i)| < ep/8) :
    ∃ B : Set Config, MeasurableSet B ∧ (siteLaw critical).real B<ep ∧ ∀ w∉B, ∀ c : Triple,
      (∀ i, |c i - a i|≤d) →
      let P := D.quad dom c; let A := D.quad dom a
      netPanel P C P.source P.target w = netPanel A C A.source A.target w := by
  let b := expandAngles a d
  let Q := D.quad dom b
  let hi := portEvents Q C Q.source Q.target
  let lo := portEvents Q C (D.openArcBank h (b 0-h)) (D.openArcBank (b 1+h) (b 2-h))
  have base := D.actual_port_brackets dom C a a dp dh (self_near dp a)
  have incl (i : Fin 3) : lo i⊆hi i := (base i).1.trans (base i).2
  obtain ⟨B,meas,cost,eq⟩ := finite_panel_sandwich (siteLaw critical) lo hi
    (fun i => port_events_meas Q C _ _ i) (fun i => port_events_meas Q C _ _ i) incl
  refine ⟨B,meas,cost.trans_lt (three_errors_lt eps (fun i => (le_abs_self _).trans (prices i).le)),?_⟩
  intro w good c near
  exact portBit_ext (eq w good _ _ (D.actual_port_brackets dom C a c dp dh near) base)

#print axioms angular_panel_good
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
