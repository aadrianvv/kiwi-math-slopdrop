import KiwiLean.R404.DriveRoute

/-! Carry the chart certificates through the same simultaneous binary
reveal tree as both Cardy tests. The recursion follows Arena.build
with the accumulated physical route as an additional invariant. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε C p : ℝ} (B : Arena U ε C p)
    (M : ∀ i, Pointed (B.view i).sites)

def Traced (a : B.pos) {V W : Set Site} {q r : Quad}
    (T : Tree B.view V W q r) : Prop :=
  ∀ ω, Route B.view M (mesh ε) a (T.result ω).1 (T.result ω).2

theorem build (link : Mapped B M) (fine : Peel.Fine ε C) {a : B.pos} {Q R : Quad}
    (ready : Ready U (B.view a).state Q R ε C)
    (fuel : ℕ) {i : B.pos} {q r : Quad} {w : ℝ} (marked : B.marked i q r)
    (track : Track (B.view a).state Q R (B.view i).state q r (mesh ε) w)
    (route : Route B.view M (mesh ε) a i w)
    (le : (B.view i).sites.ncard ≤ fuel) :
    ∃ T : Tree B.view (B.view i).sites (B.view i).white q r,
      (¬ Reached (mesh ε) w (dt (B.view a).state (B.view i).state) → T.queries) ∧
        B.Complete (B.view a).state Q R T ∧ Traced B M a T := by
  induction fuel generalizing i q r w with
  | zero =>
    have pos := (ncard_pos (B.finite marked)).mpr ⟨0,(B.sound i).zero⟩
    omega
  | succ n ih =>
    have ok := track.clear fine ready
    by_cases hit : Reached (mesh ε) w (dt (B.view a).state (B.view i).state)
    · exact ⟨.leaf i w,fun before => (before hit).elim,
        fun _ => ⟨track,track.last hit,B.cardy i q r marked ok.close ok.early⟩,
        fun _ => route⟩
    obtain ⟨s,joined⟩ := link i q r marked ok.close ok.early ok.gap
    have children (c : Bool) :
        ∃ T : Tree B.view (keep (B.view i).sites s.site) (advance (B.view i).white s.site c)
          (s.first c) (s.second c),
          B.Complete (B.view a).state Q R T ∧ Traced B M a T := by
      have count : (B.view (s.next c)).sites.ncard ≤ n := by
        rw [s.sites c]
        have strict := ncard_lt_ncard (Strategy.reduces s.legal) (B.finite marked)
        omega
      have step : Route B.view M (mesh ε) a (s.next c) (w + (s.arc c).tip) := by
        rw [(joined c).2]
        exact .move route (not_reached hit).1 (Classical.choice (joined c).1)
      obtain ⟨T,_,complete⟩ := ih (s.valid c) (track.next hit fine.tiny s c) step count
      rw [← s.sites c,← s.white c]
      exact ⟨T,complete⟩
    choose rest done using children
    exact ⟨.ask s.site s.legal s.first s.second s.revealQ s.revealR rest,fun _ => trivial,
      fun ω => (done (ω s.site)).1 ω,fun ω => (done (ω s.site)).2 ω⟩

#print axioms build

end
end KiwiLean.R404.Triangular.Drive
