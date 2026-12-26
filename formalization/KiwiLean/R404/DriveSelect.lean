import KiwiLean.R404.DriveBuild

/-! A decision with a pathwise chart certificate. In the halt case the
driver and both chart endpoints remain fixed. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε C p K A : ℝ} (B : Arena U ε C p)
    (M : ∀ i, Pointed (B.view i).sites)

theorem segment (link : Mapped B M) (fine : Peel.Fine ε C) (i : B.pos)
    (early : (B.view i).state.clock < log (radius U)/2)
    (gap : ε < 2*π-(B.view i).state.angle) :
    ∃ s : Segment B.view i ε C, Traced B M i s.tree := by
  obtain ⟨Q,R,mark,close⟩ := B.select i early gap
  have ready : Ready U (B.view i).state Q R ε C := ⟨early,gap,close⟩
  have up := mesh_pos fine.pos
  have start := Track.start up (B.view i).state Q R
  obtain ⟨T,asks,done,traced⟩ := build B M link fine ready _ mark start .start le_rfl
  have ok := start.clear fine ready
  have acc := B.cardy i Q R mark ok.close ok.early
  obtain ⟨q,r⟩ := B.marks i Q R mark
  exact ⟨⟨Q,R,q,r,T,asks (not_reached_zero up _),gap.le,
    fun ω => (done ω).exit,fun ω => (done ω).track.other,
    ⟨close.reg,acc.reg,fun ω => (done ω).track.reg,fun ω => (done ω).accurate.reg⟩,
    ⟨close.sk,acc.sk,fun ω => (done ω).track.sk,fun ω => (done ω).accurate.sk⟩⟩,traced⟩

def motion {ι : Type} {X : ι → Frame} {i : ι} {N b : ℝ}
    (d : Decision U X i ε K A N b) : Config → ℝ :=
  match d with
  | .halt _ => fun _ => 0
  | .go _ r => r.tip

theorem decide_route (link : Mapped B M) (fine : Peel.Fine ε C)
    (pos : 0 < p) (pg : p < 1) (tiny : ε ≤ 1/100)
    (size : Layer ε K A) (large : 3072 ≤ A) (bound : C ≤ A)
    (small : C*mesh ε^3 ≤ 1/2) (i : B.pos) :
    ∃ d : Decision U B.view i ε K A (ringBudget p) (ringExponent p),
      ∀ ω, Route B.view M (mesh ε) i (d.dest ω) (motion d ω) := by
  rcases lt_or_ge (B.view i).state.clock (log (radius U)/2) with early|late
  · rcases lt_or_ge ε (2*π-(B.view i).state.angle) with long|short
    · obtain ⟨s,traced⟩ := segment B M link fine i early long
      exact ⟨.go early.le (s.round size large bound small),traced⟩
    obtain ⟨g,block⟩ := B.shortArc i early short
    refine ⟨.halt (Or.inr ⟨short,g.chart,?_⟩),fun _ => .start⟩
    exact (g.breach_power size.positive tiny pos pg block).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg size.positive.le _))
  exact ⟨.halt (Or.inl late),fun _ => .start⟩

#print axioms decide_route

end
end KiwiLean.R404.Triangular.Drive
