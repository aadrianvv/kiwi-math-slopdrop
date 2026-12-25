import KiwiLean.R404.RingWiredLocalization
import KiwiLean.R404.RingRawOpposite
/-! # A bounded physical observation for the two oppositely wired color crossings
The ambient quad and its normalized diameter are arbitrary. No new bank is
put on the truncation boundary. Only the original four banks are used. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.Triangular.RimRead
theorem disjoint_raw_opposite {V A B : Set Site} (D : Pointed V) (z : Triple) (av:A⊆V) (bv:B⊆V)
    (dis:Disjoint A B) :
    across A (D.openArcBank 0 (z 0)) (D.openArcBank (z 1) (z 2)) →
    ¬across B (D.openArcBank (z 0) (z 1)) (D.openArcBank (z 2) (2*π)) := by
  rintro ⟨x,hx,y,hy,w⟩ ⟨u,hu,v,hv,q⟩
  have aa : A⊆A∩V := fun _ h => ⟨h,av h⟩
  have bb : B⊆Aᶜ∩V := fun _ h => ⟨fun a => disjoint_left.mp dis a h,bv h⟩
  exact D.raw_opposite z A ⟨x,hx,y,hy,w.mono aa⟩ ⟨u,hu,v,hv,q.mono bb⟩
theorem double_wire_local {V W C B : Set Site} (D : Pointed V) (z : Triple) (core : C⊆B)
    (noWhite:¬shoulderEscape W C B) (noBlack:¬shoulderEscape Wᶜ C B) :
    let U₁ := (W∪C)∩V; let U₂ := (Wᶜ∪C)∩V
    let P₁ := D.openArcBank 0 (z 0); let T₁ := D.openArcBank (z 1) (z 2)
    let P₂ := D.openArcBank (z 0) (z 1); let T₂ := D.openArcBank (z 2) (2*π)
    (across U₁ P₁ T₁ ∧ across U₂ P₂ T₂) ↔
      (across (U₁∩B) P₁ T₁ ∧ across (U₂∩B) P₂ T₂) := by
  dsimp only
  apply double_wired_truncate core (fun _ h => h.1.1.resolve_right h.2)
    (fun _ h => h.1.1.resolve_right h.2) _ _ noWhite noBlack
  · intro black white
    have dis : Disjoint (((W∪C)∩V)∩Cᶜ) ((Wᶜ∪C)∩V) := by
      apply disjoint_left.mpr
      exact fun _ a b => (b.1.resolve_right a.2) (a.1.1.resolve_right a.2)
    exact D.disjoint_raw_opposite z (fun _ h=>h.1.2) inter_subset_right dis white black
  intro white black
  have dis : Disjoint ((W∪C)∩V) (((Wᶜ∪C)∩V)∩Cᶜ) := by
    apply disjoint_left.mpr
    exact fun _ a b => (b.1.1.resolve_right b.2) (a.1.resolve_right b.2)
  exact D.disjoint_raw_opposite z inter_subset_right (fun _ h=>h.1.2) dis white black
#print axioms double_wire_local
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
