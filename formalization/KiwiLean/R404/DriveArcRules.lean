import KiwiLean.R404.DriveArcBuild
import KiwiLean.R404.DriveSelect

/-! Every stage of the charted plan carries all auxiliary marks.
Once the full exploration stops, the auxiliary state remains fixed. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

variable {ι : Type} {U : Set Site} {ε C p K A : ℝ} (B : Arena U ε C p)
    (M : ∀ i, Pointed (B.view i).sites) (N : ∀ i, ι → Mark (M i))

theorem segment (link : Mapped B M N) (fine : Peel.Fine ε C) (i : B.pos)
    (early : (B.view i).state.clock < log (radius U)/2)
    (gap : ε < 2*π-(B.view i).state.angle) :
    ∃ s : Segment B.view i ε C, Traced B M N i (fun _ => True) s.tree := by
  obtain ⟨Q,R,mark,close⟩ := B.select i early gap
  have ready : Ready U (B.view i).state Q R ε C := ⟨early,gap,close⟩
  have up := mesh_pos fine.pos
  have start := Track.start up (B.view i).state Q R
  obtain ⟨T,asks,done,traced⟩ := build B M N link fine ready _ mark start .start
    (fun _ => True) (fun ω _ _ => by rw [dt,sub_self];exact Shadow.start _ ω _) le_rfl
  have ok := start.clear fine ready
  have acc := B.cardy i Q R mark ok.close ok.early
  obtain ⟨q,r⟩ := B.marks i Q R mark
  exact ⟨⟨Q,R,q,r,T,asks (not_reached_zero up _),gap.le,
    fun ω => (done ω).exit,fun ω => (done ω).track.other,
    ⟨close.reg,acc.reg,fun ω => (done ω).track.reg,fun ω => (done ω).accurate.reg⟩,
    ⟨close.sk,acc.sk,fun ω => (done ω).track.sk,fun ω => (done ω).accurate.sk⟩⟩,traced⟩

theorem decide_route (link : Mapped B M N) (fine : Peel.Fine ε C)
    (pos : 0 < p) (pg : p < 1) (tiny : ε ≤ 1/100)
    (size : Layer ε K A) (large : 3072 ≤ A) (bound : C ≤ A)
    (small : C*mesh ε^3 ≤ 1/2) (i : B.pos) :
    ∃ d : Decision U B.view i ε K A (ringBudget p) (ringExponent p),
      ∀ ω, Route B.view M (mesh ε) i (d.dest ω) (motion d ω) ∧
        ∀ j, Carries (N i j) (N (d.dest ω) j) ω (mesh ε) (motion d ω)
          (dt (B.view i).state (B.view (d.dest ω)).state) := by
  rcases lt_or_ge (B.view i).state.clock (log (radius U)/2) with early|late
  · rcases lt_or_ge ε (2*π-(B.view i).state.angle) with long|short
    · obtain ⟨s,traced⟩ := segment B M N link fine i early long
      exact ⟨.go early.le (s.round size large bound small),fun ω => ⟨(traced ω).1,(traced ω).2 trivial⟩⟩
    obtain ⟨g,block⟩ := B.shortArc i early short
    refine ⟨.halt (Or.inr ⟨short,g.chart,?_⟩),fun ω => ⟨.start,fun _ => by simp only [Decision.dest,dt,sub_self];exact Shadow.start _ ω _⟩⟩
    exact (g.breach_power size.positive tiny pos pg block).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg size.positive.le _))
  exact ⟨.halt (Or.inl late),fun ω => ⟨.start,fun _ => by simp only [Decision.dest,dt,sub_self];exact Shadow.start _ ω _⟩⟩

#print axioms decide_route

end Shadow

end
end KiwiLean.R404.Triangular.Drive
