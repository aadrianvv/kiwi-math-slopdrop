import KiwiLean.R404.RingBankFootprint
import KiwiLean.R404.RingMovingAngleBrackets
import KiwiLean.R404.RingPortBits
/-! # Actual punctured edge events lie between fixed bank menu events -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.RingTransfer KiwiLean.R404.Triangular.RimRead
theorem bank_inclusion {V : Set Site} (D : Pointed V) {a b c d : ℝ}
    (left : c≤a) (right : b≤d) : D.openArcBank a b ⊆ D.openArcBank c d := by
  rintro x ⟨y,e,lo,hi⟩
  exact ⟨y,e,left.trans_lt lo,hi.trans_le right⟩

theorem actual_port_brackets {V : Set Site} (D : Pointed V) (dom : Domain V)
    (C : Set Site) (a c : Triple) {d h : ℝ} (dp : 0≤d) (dh : 2*d≤h)
    (hd : ∀ i, |c i-a i|≤d) (i : Fin 3) :
    let b := expandAngles a d
    let Q := D.quad dom b
    let P := D.quad dom c
    portEvents Q C (D.openArcBank h (b 0-h)) (D.openArcBank (b 1+h) (b 2-h)) i ⊆ portEvents P C P.source P.target i ∧
    portEvents P C P.source P.target i ⊆ portEvents Q C Q.source Q.target i := by
  let b := expandAngles a d
  let Q := D.quad dom b
  let P := D.quad dom c
  obtain ⟨hp,s0,s1,l0,l1,r0,r1⟩ := nested_angles dp dh hd
  obtain ⟨ps,pt⟩ := D.quad_banks dom c
  obtain ⟨qs,qt⟩ := D.quad_banks dom b
  change _ ⊆ portEvents P C P.source P.target i ∧ _ ⊆ portEvents Q C Q.source Q.target i
  have ps' : P.source = D.openArcBank 0 (c 0) := ps
  have pt' : P.target = D.openArcBank (c 1) (c 2) := pt
  have qs' : Q.source = D.openArcBank 0 (b 0) := qs
  have qt' : Q.target = D.openArcBank (b 1) (b 2) := qt
  rw [ps',pt',qs',qt']
  exact ⟨port_events_mono (Q:=Q) (Q':=P) rfl C (D.bank_inclusion hp s0) (D.bank_inclusion l1 r0) i,
    port_events_mono (Q:=P) (Q':=Q) rfl C (D.bank_inclusion le_rfl s1) (D.bank_inclusion l0 r1) i⟩
#print axioms actual_port_brackets
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
