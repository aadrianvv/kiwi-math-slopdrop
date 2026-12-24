import KiwiLean.R404.TriangularOrdinaryBK
import KiwiLean.R404.Dec24RoundSixWindow
import KiwiLean.R404.Dec24OrdinaryRectBlocking
/-! Package the actual physical-radius, unordered six-arm estimate and the
ordinary 803:1 parallelogram RSW estimate via checked circumferential
blocking and independent product BK. No conditional shortcut law, cyclic
ordering of four black/two white arms, or all-integer-scale assertion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
open scoped ENNReal Topology
theorem published_shortcuts (p:ℝ→Set.Icc (0:ℝ) 1) {D C β d q:ℝ} (Dpos:0<D) (cp:0≤C)
    (bp:0<β) (dp:0<d)(qp:0<q) (six:PublishedRound p D C β)
    (rsw:∀ᶠ R:ℝ in atTop, ∀ n:ℕ,1≤n→(n:ℝ)≤d*R →
      q≤(siteLaw (unitInterval.symm (p R))).real (horizontalRect 0 0 (803*n) n)) :
    ∃ b B,0<b ∧ b≤1 ∧ 0≤B ∧ ShortcutUnitPublishedInputs p b B β := by
  obtain ⟨b,bp',b1,block⟩:=blocking_from_strips p dp qp rsw
  obtain ⟨B,Bp,bound⟩:=shortcut_six_of_round p Dpos cp bp six
  exact ⟨b,B,bp',b1,Bp,ShortcutUnitPublishedInputs.of_blocking_six block bound⟩
#print axioms published_shortcuts
end KiwiLean.R404.Triangular.OrdinaryArms
