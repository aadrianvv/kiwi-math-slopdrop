import KiwiLean.R404.DriveArcLag

/-! First entry of the secondary angle into a terminal layer.
Its physical component is unchanged through the entire stopping stage. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace TrackArc
open ChartPlan
variable {U : Set Site} {ε K A M b p : ℝ} {P : ChartPlan U ε K A M b}
    (T : TrackArc P p) (ω : Config)


variable (d : ℝ)
def hit := Nat.find
  (show ∃ j, j = U.ncard ∨ 2*π-T.angle ω j ≤ d from ⟨_,Or.inl rfl⟩)

theorem hit_spec :
    T.hit ω d = U.ncard ∨ 2*π-T.angle ω (T.hit ω d) ≤ d := by
  unfold hit
  exact Nat.find_spec (show ∃ j, j = U.ncard ∨ 2*π-T.angle ω j ≤ d from ⟨_,Or.inl rfl⟩)

theorem hit_le {j : ℕ} (h : j = U.ncard ∨ 2*π-T.angle ω j ≤ d) :
    T.hit ω d ≤ j := Nat.find_min' _ h

theorem hit_bound : T.hit ω d ≤ U.ncard := T.hit_le ω d (.inl rfl)

theorem before {j : ℕ} (h : j < T.hit ω d) : d < (T.mark (P.stage j ω)).width := by
  apply lt_of_not_ge
  intro small
  exact h.not_ge (T.hit_le ω d (.inr (by rwa [angle,Mark.angle,sub_sub_cancel])))

theorem hit_mono : Antitone (T.hit ω) := by
  intro c d cd
  exact T.hit_le ω d ((T.hit_spec ω c).imp_right (fun h => h.trans cd))

theorem small_at_hit (dom : Domain U) (low : ε ≤ d)
    (early : clock P ω (T.hit ω d) < log (radius U)/2) :
    (T.mark (P.stage (T.hit ω d) ω)).width ≤ d := by
  rcases T.hit_spec ω d with stop | small
  · rw [stop] at early ⊢
    have e := ((P.toPlan.cut dom.1 ω).resolve_left early.not_ge).1.trans low
    have q := T.order (P.stage U.ncard ω)
    unfold Mark.angle at q
    linarith only [e,q]
  rwa [angle,Mark.angle,sub_sub_cancel] at small

theorem preserved (low : 40*mesh ε ≤ d) {j : ℕ} (hj : j ≤ T.hit ω d) :
    (T.mark (P.stage j ω)).body ω = (T.mark P.first).body ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact ((T.carry_stage ω j) (low.trans (T.before ω d hj).le)).1.trans
      (ih (Nat.le_of_succ_le hj))

theorem history {ν : Config} (eq : ∀ k ≤ T.hit ω d, P.stage k ω = P.stage k ν) :
    T.hit ν d ≤ T.hit ω d := by
  apply T.hit_le ν d
  unfold angle
  rw [← eq _ le_rfl]
  exact T.hit_spec ω d

theorem same_hit {ν : Config} {j : ℕ} (eq : ∀ k ≤ j, P.stage k ω = P.stage k ν)
    (h : T.hit ω d = j) : T.hit ν d = j := by
  have le : T.hit ν d ≤ T.hit ω d := T.history ω d (by rwa [h])
  exact (le_antisymm le (T.history ν d (fun k hk =>
    (eq k (hk.trans (le.trans h.le))).symm))).trans h

#print axioms preserved
#print axioms small_at_hit

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive
