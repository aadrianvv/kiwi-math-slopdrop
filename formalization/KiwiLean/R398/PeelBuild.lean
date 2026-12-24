import KiwiLean.R398.PeelClearance

/-!
# Constructing a simultaneous binary tree by decreasing site count

The recursion cannot exhaust its fuel before the threshold. On both
colors the same legal query removes one site, all mark tracks extend,
and the terminal accuracy estimate applies to the actual reached
quadrilateral pair.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure Finished (z : State) (Q R : Quad) (y : State) (q r : Quad) (ε C w : ℝ) : Prop where
  track : Track z Q R y q r (mesh ε) w
  exit : Exit (mesh ε) w (dt z y)
  accurate : PairAccurate q r (C*mesh ε^3)

namespace Arena

variable {U : Set Site} {ε C p : ℝ} (B : Arena U ε C p)

def Complete (z : State) (Q R : Quad) {V W : Set Site} {q r : Quad}
    (T : Tree B.view V W q r) : Prop :=
  ∀ ω, Finished z Q R (B.view (T.result ω).1).state (T.first.final ω) (T.second.final ω)
    ε C (T.result ω).2

theorem finite {i : B.pos} {q r : Quad} (marked : B.marked i q r) :
    (B.view i).sites.Finite := by
  rw [← (B.marks i q r marked).1]
  exact q.domain.1

theorem build (fine : Fine ε C) {z : State} {Q R : Quad} (ready : Ready U z Q R ε C)
    (fuel : ℕ) {i : B.pos} {q r : Quad} {w : ℝ} (marked : B.marked i q r)
    (track : Track z Q R (B.view i).state q r (mesh ε) w)
    (le : (B.view i).sites.ncard ≤ fuel) :
    ∃ T : Tree B.view (B.view i).sites (B.view i).white q r,
      (¬ Reached (mesh ε) w (dt z (B.view i).state) → T.queries) ∧ B.Complete z Q R T := by
  induction fuel generalizing i q r w with
  | zero =>
    have pos := (ncard_pos (B.finite marked)).mpr ⟨0,(B.sound i).zero⟩
    omega
  | succ n ih =>
    have ok := track.clear fine ready
    by_cases hit : Reached (mesh ε) w (dt z (B.view i).state)
    · exact ⟨.leaf i w,fun before => (before hit).elim,
        fun _ => ⟨track,track.last hit,B.cardy i q r marked ok.close ok.early⟩⟩
    obtain ⟨s⟩ := B.reveal i q r marked ok.close ok.early ok.gap
    have children (c : Bool) :
        ∃ T : Tree B.view (keep (B.view i).sites s.site) (advance (B.view i).white s.site c)
          (s.first c) (s.second c), B.Complete z Q R T := by
      have count : (B.view (s.next c)).sites.ncard ≤ n := by
        rw [s.sites c]
        have strict := ncard_lt_ncard (Strategy.reduces s.legal) (B.finite marked)
        omega
      obtain ⟨T,_,complete⟩ := ih (s.valid c) (track.next hit fine.tiny s c) count
      rw [← s.sites c,← s.white c]
      exact ⟨T,complete⟩
    choose rest done using children
    refine ⟨.ask s.site s.legal s.first s.second s.revealQ s.revealR rest,fun _ => trivial,?_⟩
    intro ω
    exact done (ω s.site) ω

end Arena
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
