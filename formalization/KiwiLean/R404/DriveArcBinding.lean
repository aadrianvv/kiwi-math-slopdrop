import KiwiLean.R404.DriveArcCarry
import KiwiLean.R404.DriveRoute

/-! The same half-edge reveal supports both the original and the
restricted wiring. Use its logarithmic transition measure to lift the
auxiliary endpoints in the chart of the current block. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

variable {ι : Type} {U : Set Site} {ε C p A β L : ℝ} (B : Arena U ε C p)
    (M : ∀ i, Pointed (B.view i).sites) (N : ∀ i, ι → Mark (M i))

def Mapped : Prop :=
  ∀ i Q R, B.marked i Q R → PairNear Q R (1/8) →
    (B.view i).state.clock ≤ log (radius U)/2 + 1/2 →
    ε/2 ≤ 2*π-(B.view i).state.angle →
    ∃ s : Turn B.view B.marked i Q R (mesh ε), ∀ c,
      Nonempty (Zoom (M i) (M (s.next c)) s.site (mesh ε)
        (dt (B.view i).state (B.view (s.next c)).state)) ∧
        (s.arc c).tip = (M i).step (M (s.next c)) ∧
        ∀ ω : Config, ω s.site = c → ∀ j, One (N i j) (N (s.next c) j) ω (mesh ε)
          (s.arc c).tip (dt (B.view i).state (B.view (s.next c)).state)

def Binds (P : Physical U A β L) (T : ∀ i, ι → Mark (P.maps i)) : Prop :=
  ∀ i Q R, P.marked i Q R → PairNear Q R (1/8) →
    L ≤ radius (P.view i).sites → 32*localError A β (P.view i).sites ≤ 2*π-(P.view i).state.angle →
    ∃ s : PhysicalStep P.view P.maps P.marked i Q R,
      ∀ j, 2*localError A β (P.view i).sites < (T i j).width →
      (∀ c, MarkOrder (P.maps i) (P.maps (s.next c)) s.site (T i j).angle
        (T (s.next c) j).angle ((s.first c).offsets 0)) ∧
      ∀ ω : Config, (T (s.next (ω s.site)) j).body ω = (T i j).body ω

theorem mapped (P : Physical U A β L) (T : ∀ i, ι → Mark (P.maps i)) (bind : Binds P T)
    (ap : 0 < A) (S : Scale ε (radius U) A β L) (diam : P.TileMesh)
    (tests : P.CardyEstimate) (rings : P.RingEstimate p) :
    Mapped ((P.atlas ap S diam tests rings).arena S.fine.tiny) P.maps T := by
  intro i Q R mark near early gap
  change (P.view i).state.clock ≤ _ at early
  change ε/2 ≤ 2*π-(P.view i).state.angle at gap
  obtain ⟨le,tiny⟩ := P.early S early
  have room : 32*localError A β (P.view i).sites ≤ 2*π-(P.view i).state.angle := by
    linarith only [tiny.le,S.fine.thin,gap,S.fine.pos]
  obtain ⟨s,aux⟩ := bind i Q R mark near le room
  have wide : 2*mesh ε ≤ 2*π-(P.view i).state.angle := by
    linarith only [gap,S.fine.thin,S.fine.pos]
  let a := s.tileStep P.sound (P.positive ap i).le tiny (diam i le) S.fine.tiny near wide
  refine ⟨a.turn S.fine.tiny,?_⟩
  intro c
  let Z := s.zoom P.sound (P.positive ap i).le tiny (diam i le) c
  refine ⟨⟨Z⟩,rfl,?_⟩
  intro ω he j h
  have big : 2*localError A β (P.view i).sites < (T i j).width := by
    linarith only [h,tiny.le,mesh_pos S.fine.pos]
  obtain ⟨order,same⟩ := aux j big
  change ω s.site = c at he
  subst c
  refine ⟨same ω,?_⟩
  intro w tip
  have low := (Z.auxiliary S.fine.tiny (central_near regular_central near.reg 0)
    (s.reg _ 0).1 (s.reg _ 0).2).2
  have move := Z.other S.fine.tiny (T i j).range.1 (by rwa [Mark.angle,sub_sub_cancel])
    (T _ j).range low (order _)
  have st := Z.transition.arc.rebase_other (Z.transition.other S.fine.tiny move) S.fine.tiny
    (by rwa [abs_neg] : |-w| ≤ mesh ε)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_sub,add_comm _ w] at st
  exact st

#print axioms mapped

end Shadow

end
end KiwiLean.R404.Triangular.Drive
