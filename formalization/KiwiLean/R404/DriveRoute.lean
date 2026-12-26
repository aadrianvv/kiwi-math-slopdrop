import KiwiLean.R398.PeelPhysicalPower

/-! Retain the actual pointed charts and the one-tile conformal
transitions as a certificate along every path of a binary round. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

inductive Route {ι : Type} (X : ι → Frame) (M : ∀ i, Pointed (X i).sites)
    (u : ℝ) (i : ι) : ι → ℝ → Prop where
  | start : Route X M u i i 0
  | move {j k : ι} {w : ℝ} {p : Site} (prev : Route X M u i j w)
      (early : |w| ≤ u) (zoom : Zoom (M j) (M k) p u (dt (X j).state (X k).state)) :
      Route X M u i k (w+(M j).step (M k))

variable {U : Set Site} {ε C p : ℝ} (B : Arena U ε C p)
    (M : ∀ i, Pointed (B.view i).sites)

def Mapped : Prop :=
  ∀ i Q R, B.marked i Q R → PairNear Q R (1/8) →
    (B.view i).state.clock ≤ log (radius U)/2 + 1/2 →
    ε/2 ≤ 2*π-(B.view i).state.angle →
    ∃ s : Turn B.view B.marked i Q R (mesh ε), ∀ c,
      Nonempty (Zoom (M i) (M (s.next c)) s.site (mesh ε)
        (dt (B.view i).state (B.view (s.next c)).state)) ∧
        (s.arc c).tip = (M i).step (M (s.next c))

theorem mapped {A β L : ℝ} (P : Physical U A β L)
    (ap : 0 < A) (S : Scale ε (radius U) A β L) (diam : P.TileMesh)
    (tests : P.CardyEstimate) (rings : P.RingEstimate p) :
    Mapped ((P.atlas ap S diam tests rings).arena S.fine.tiny) P.maps := by
  intro i Q R mark near early gap
  change (P.view i).state.clock ≤ _ at early
  change ε/2 ≤ 2*π-(P.view i).state.angle at gap
  obtain ⟨le,tiny⟩ := P.early S early
  have room : 32*localError A β (P.view i).sites ≤ 2*π-(P.view i).state.angle := by
    linarith only [tiny.le,S.fine.thin,gap,S.fine.pos]
  obtain ⟨s⟩ := P.reveal i Q R mark near le room
  have wide : 2*mesh ε ≤ 2*π-(P.view i).state.angle := by
    linarith only [gap,S.fine.thin,S.fine.pos]
  let a := s.tileStep P.sound (P.positive ap i).le tiny (diam i le) S.fine.tiny near wide
  exact ⟨a.turn S.fine.tiny,fun c =>
    ⟨⟨s.zoom P.sound (P.positive ap i).le tiny (diam i le) c⟩,rfl⟩⟩

#print axioms mapped

end
end KiwiLean.R404.Triangular.Drive
