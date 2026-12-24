import KiwiLean.R398.PeelPhysical

/-!
# Physical local estimates imply the vertical-line transform estimate

The three quantitative inputs are the tile mesh, accuracy of the
two marked crossing tests, and a fixed gap for one ring at a time.
The qualitative data require actual pointed charts and legal
order-compatible tile replacements. No Brownian exit-law or
separate boundary-displacement estimate is an input.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def Physical.atlas {U : Set Site} {A β L ε p : ℝ} (P : Physical U A β L)
    (ap : 0 < A) (S : Scale ε (radius U) A β L) (diam : P.TileMesh)
    (tests : P.CardyEstimate) (rings : P.RingEstimate p) : Atlas U ε 1 p where
  pos := P.pos
  view := P.view
  first := P.first
  sites := P.sites
  exterior := P.exterior
  starts := P.starts
  sound := P.sound
  marked := P.marked
  marks := P.marks
  select := P.choose S ap diam
  reveal i Q R marked near early gap := by
    obtain ⟨le,tiny⟩ := P.early S early
    have room : 32*localError A β (P.view i).sites ≤ 2*π-(P.view i).state.angle := by
      linarith only [tiny.le,S.fine.thin,gap,S.fine.pos]
    obtain ⟨s⟩ := P.reveal i Q R marked near le room
    exact ⟨s.tileStep P.sound (P.positive ap i).le tiny (diam i le) S.fine.tiny near
      (by linarith only [gap,S.fine.thin,S.fine.pos])⟩
  cardy i Q R marked near early := by
    obtain ⟨le,tiny⟩ := P.early S early
    have close := tests i Q R marked near le
    have cmp : localError A β (P.view i).sites ≤ 1*mesh ε^3 := by
      linarith only [cubic tiny,P.positive ap i]
    exact ⟨close.reg.trans cmp,close.sk.trans cmp⟩
  shortArc := P.shield S diam rings

def PhysicalPower : Prop :=
  ∃ A β L p R₀ : ℝ, 0 < A ∧ 0 < β ∧ 0 < p ∧ p < 1 ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ P : Physical U A β L, P.TileMesh ∧ P.CardyEstimate ∧ P.RingEstimate p

theorem PhysicalPower.atlas (h : PhysicalPower) : AtlasPower := by
  obtain ⟨A,β,L,p,R₀,ap,bp,pp,lt,build⟩ := h
  obtain ⟨N,hn⟩ := eventually_atTop.mp (scale_eventually ap bp L)
  refine ⟨β/120,1,p,max R₀ N,by positivity,zero_le_one,pp,lt,?_⟩
  intro U dom big
  obtain ⟨r,n⟩ := max_le_iff.mp big
  obtain ⟨P,mesh,tests,rings⟩ := build U dom r
  exact ⟨P.atlas ap (hn _ n) mesh tests rings⟩

theorem PhysicalPower.transform_power (h : PhysicalPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := h.atlas.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
