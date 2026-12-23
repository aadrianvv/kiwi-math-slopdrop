import KiwiLean.R404.Dec23RecordAxisLaws
import KiwiLean.R398.Dec23CriticalStripWindows

/-! No percolation estimates are assumed. A uniform positive constant for ordinary
critical crossings gives every actual red and blue canonical bridge at every scale. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical
noncomputable section

theorem critical_record_crossings : ∃ q : ℝ, 0<q ∧
    (∀ k l : ℕ, 0<l → ∀ i : ShieldClosedIndex,
      q ≤ (siteLaw critical).real (literalShieldClosedTest k l i).event) ∧
    (∀ l : ℕ, 4≤l → q ≤ (siteLaw critical).real (literalRootBridgeTest l).event ∧
      ∀ i : ShieldOpenIndex, i.1≠0 → q ≤ (siteLaw critical).real (literalShieldBridgeTest l i).event) := by
  obtain ⟨q,qp,windows⟩:=record_critical_strip_windows
  have ds : unitInterval.symm critical = critical := by
    apply Subtype.ext;change 1-(1/2:ℝ)=1/2;norm_num
  refine ⟨q^65,pow_pos qp _,?_,?_⟩
  · intro k l hl i
    have H : StripWindow (unitInterval.symm critical) q l := by rw [ds];exact windows l
    exact literal_closed_strip_lower H hl hl (J:=32) (by decide) (by omega) i
  · intro l hl
    exact literal_bridges_strip_lower (windows l) (by omega) hl (J:=32) (by decide) (by omega)

#print axioms critical_record_crossings
end
end KiwiLean.R404.Triangular.RecordCross
