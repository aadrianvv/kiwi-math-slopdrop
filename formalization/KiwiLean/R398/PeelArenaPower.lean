import KiwiLean.R398.PeelBuild

/-!
# Single-tile local data imply the absolute transform

Both the binary tree of each block and the global history of
stopped blocks are now derived, including absence of premature
stops. The quantitative Cardy estimate, the analytic and geometric
one-tile hypotheses, and the ring gap are still inputs.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

namespace Arena

variable {U : Set Site} {ε C p : ℝ} (B : Arena U ε C p)

theorem segment (fine : Fine ε C) (i : B.pos)
    (early : (B.view i).state.clock < log (radius U)/2)
    (gap : ε < 2*π-(B.view i).state.angle) :
    Nonempty (Segment B.view i ε C) := by
  obtain ⟨Q,R,mark,close⟩ := B.select i early gap
  have ready : Ready U (B.view i).state Q R ε C := ⟨early,gap,close⟩
  have up := mesh_pos fine.pos
  have start := Track.start up (B.view i).state Q R
  obtain ⟨T,asks,done⟩ := B.build fine ready _ mark start le_rfl
  have ok := start.clear fine ready
  have acc := B.cardy i Q R mark ok.close ok.early
  obtain ⟨q,r⟩ := B.marks i Q R mark
  exact ⟨⟨Q,R,q,r,T,asks (not_reached_zero up _),gap.le,
    fun ω => (done ω).exit,fun ω => (done ω).track.other,
    ⟨close.reg,acc.reg,fun ω => (done ω).track.reg,fun ω => (done ω).accurate.reg⟩,
    ⟨close.sk,acc.sk,fun ω => (done ω).track.sk,fun ω => (done ω).accurate.sk⟩⟩⟩

def engine (fine : Fine ε C) : Engine U ε C p where
  pos := B.pos
  view := B.view
  first := B.first
  sites := B.sites
  exterior := B.exterior
  starts := B.starts
  sound := B.sound
  openArc := B.segment fine
  shortArc := B.shortArc

end Arena

def ArenaPower : Prop :=
  ∃ q C p R₀ : ℝ, 0 < q ∧ 0 ≤ C ∧ 0 < p ∧ p < 1 ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U → Nonempty (Arena U (radius U ^ (-q)) C p)

theorem ArenaPower.engine (h : ArenaPower) : EnginePower := by
  obtain ⟨q,C,p,R₀,qp,cp,pos,gap,build⟩ := h
  obtain ⟨N,hn⟩ := eventually_atTop.mp (fine_eventually qp cp)
  refine ⟨q,C,p,max R₀ N,qp,cp,pos,gap,?_⟩
  intro U dom big
  obtain ⟨r,n⟩ := max_le_iff.mp big
  obtain ⟨B⟩ := build U dom r
  exact ⟨B.engine (hn _ n)⟩

theorem ArenaPower.transform_power (h : ArenaPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := h.engine.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
